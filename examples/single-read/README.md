# One read, as in the article

The article's simple query: `SELECT available FROM alice WHERE id = 'item'`, for
a version of the availability example without the index. `Client.bend` is the
program, `ClientProof.bend` its certificate and `Configuration.bend` the law:
a caller may only read the `available` column of their own table.

```sh
make build
(ulimit -s unlimited
 flock /tmp/jaydb2-experiments-heavy.lock python3 -B examples/single-read/check.py)
```

The check runs the real service: Alice and Bob each read their own row, and a
variant that names Bob's table is rejected at admission.
