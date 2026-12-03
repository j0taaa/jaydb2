#!/usr/bin/env python3
"""Run the article's single-read example against the real service.

Alice and Bob each read their own row. The variant that names Bob's table is
rejected at admission, with the state unchanged.
Run under flock /tmp/jaydb2-experiments-heavy.lock, after make build.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tests.service.test_end_to_end import Server

HERE = Path(__file__).resolve().parent


def main():
    code, proof = ((HERE/name).read_text() for name in ('Client.bend', 'ClientProof.bend'))
    foreign = code.replace('D.Application{id}', 'D.Application{"bob"}')
    assert foreign != code
    server = Server(HERE)
    try:
        for label, program, credential, expected in (
                ('alice reads her row', code, 'alice-token', {'status': 'success', 'value': True}),
                ('bob reads his row', code, 'bob-token', {'status': 'success', 'value': False}),
                ('program naming bob is rejected', foreign, 'alice-token', {'status': 'certificate', 'value': None}),
                ('alice still reads her row', code, 'alice-token', {'status': 'success', 'value': True})):
            result = server.call(program, proof, credential)
            assert result == expected, (label, result, expected, server.diagnostics())
            print('PASS', label, result, flush=True)
        server.finish()
    finally:
        server.close()


if __name__ == '__main__':
    main()
