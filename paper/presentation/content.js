'use strict';
/* ───────────────────────── Deck building blocks (API) ─────────────────────────
 Diagrams (inside figure(name, body, height=460, width=1400), an SVG on a 1400-wide grid):
   box(x,y,w,h,title,lines,kind)  kind '' | 'accept' | 'reject'; '|' splits lines
   edge(d,kind)  path with arrowhead; kind 'deny' for coral;  label(x,y,'a|b',cls)
   step(n,svg)   SVG group revealed on the n-th → press (HTML: class="fragment" data-step="n")
 Icons (24×24 line icons, stroke currentColor; names: Object.keys(ICONS)):
   icon(name,{size=40,cls,title})       inline <svg class="icon">; color via cls, e.g. 'tone-green'
   badge(name,{size=64,tone,cls})       icon on a tinted disc; tone green|mint|coral|gold|ink|muted
   iconAt(name,x,y,size=48,cls)         inside a diagram SVG; cls goes on an outer <g> (anim-* safe)
   tones: tone-ink|paper|green|mint|coral|gold|muted (green/coral/gold/muted lighten on .dark slides)
 Logo: logo(variant='dark'|'light'|'mark'|'mark-light', cls) → <img class="deck-logo">.
   Files in assets/: jaydb2-logo.svg, jaydb2-logo-light.svg, jaydb2-mark.svg, jaydb2-mark-light.svg
   (wordmark converted to outlines, so it renders without the font).
 Automatic entry animations: play every time a slide is shown, no key press. Put a class on any
   HTML or SVG element: anim-fade, anim-fade-up, anim-grow-x (bars, from the left), anim-grow-y
   (from the bottom), anim-pop (scale in), anim-draw (stroke draws along the shape; player.js adds
   pathLength="1" when missing, so use it on solid strokes; dash patterns and markers are not drawn).
   Stagger with --d (delay) and override duration with --dur: style="--d:.3s;--dur:1.2s" or ${delay(.3)}.
   Do not put anim-* on an element that has its own transform attribute; wrap it in a <g> instead.
   Inside a step (fragment) the animation waits and starts when the step is revealed, with --d
   counted from the reveal; going back and forward replays it. Prefer anim-* on a child of the
   fragment, not on the fragment element itself.
   Final state is shown in print/PDF, with prefers-reduced-motion, and on slides not currently shown.
 Image assets: save to paper/presentation/assets/ (.webp, .svg; add other types to inline_asset's
   mime map in paper/build_presentation.py) and reference as "assets/<file>" in content.js or CSS;
   the builder inlines every such reference as a data URI, so the deck stays one offline HTML file.
──────────────────────────────────────────────────────────────────────────────── */
const E=window.JAYDB2_EVIDENCE;
const value=name=>{if(!(name in E))throw Error('Missing evidence macro: '+name);return Number(E[name]);};
const pt=(n,d=2)=>Number(n).toLocaleString('pt-BR',{minimumFractionDigits:d,maximumFractionDigits:d});
const repo='https://github.com/j0taaa/jaydb2';
const source=(label,path)=>({label,url:repo+'/blob/main/'+path});
const sources={
  artifact:source('Repositório','README.md'),
  laws:source('Leis e certificados','contract/README.md'),
  evidence:source('Experimentos e reprodução','paper/README.md'),
  rls:source('Aplicação de notas','applications/rls/README.md'),
  proofs:source('Teoremas e base de confiança','proof/README.md'),
  voucher:source('Vouchers e recibos','applications/vouchers/README.md'),
  prepared:source('Programas preparados','tools/service/PREPARED_PROGRAMS.md'),
  gpu:source('Execução GPU e confiança','tools/service/SIMPLE_SERVICE.md'),
  simulation:source('Simulação certificada','applications/simulation/README.md'),
  compute:source('E6: dados e limites','paper/evidence/simulation.md'),
  ai:source('Declaração de uso de IA','paper/main.tex'),
  necula:{label:'Necula (1997), Proof-carrying code, POPL',url:'https://doi.org/10.1145/263699.263712'},
  servicenow:{label:'BleepingComputer: ServiceNow, 09/06/2026',url:'https://www.bleepingcomputer.com/news/security/servicenow-discloses-security-incident-exposing-customer-data/'},
  gtig:{label:'Google Threat Intelligence Group, 16/11/2026',url:'https://cloud.google.com/blog/topics/threat-intelligence/agentic-threat-activity-crosses-a-significant-threshold'},
  baldur:{label:'First et al. (2023), Baldur, ESEC/FSE',url:'https://doi.org/10.1145/3611643.3616243'},
  misu:{label:'Misu et al. (2024), Dafny verificado, FSE',url:'https://doi.org/10.1145/3643763'},
  autoverus:{label:'Yang et al. (2025), AutoVerus, OOPSLA',url:'https://doi.org/10.1145/3763174'}
};
// Diagrams describe logical dependencies, not physical scheduling or proved trust layers.
const esc=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const label=(x,y,lines,cls='')=>`<text x="${x}" y="${y}" class="${cls}">${lines.split('|').map((t,i)=>`<tspan x="${x}" dy="${i?36:0}">${esc(t)}</tspan>`).join('')}</text>`;
const box=(x,y,w,h,title,lines='',kind='')=>`<rect class="box ${kind}" x="${x}" y="${y}" width="${w}" height="${h}" rx="8"/>${label(x+24,y+43,title,'box-title')}${lines?label(x+24,y+85,lines):''}`;
const edge=(d,kind='')=>`<path class="edge ${kind}" d="${d}" marker-end="url(#${kind==='deny'?'deny-tip':'flow-tip'})"/>`;
let figureSequence=0;
const step=(n,svg)=>`<g class="fragment" data-step="${n}">${svg}</g>`;
const figure=(name,body,height=460,width=1400)=>`<svg class="system-figure" viewBox="0 0 ${width} ${height}" role="img" aria-label="${name}"><defs><marker id="flow-tip" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="9" markerHeight="9" orient="auto-start-reverse"><path d="M0 0L10 5L0 10Z" fill="#087869"/></marker><marker id="deny-tip" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="9" markerHeight="9" orient="auto-start-reverse"><path d="M0 0L10 5L0 10Z" fill="#b24a32"/></marker></defs>${body}</svg>`.replaceAll('flow-tip',`flow-tip-${figureSequence}`).replaceAll('deny-tip',`deny-tip-${figureSequence++}`);
// Line icons: 24×24 grid, stroke currentColor, 1.75 stroke, round caps/joins. Dots are zero-length round-capped strokes.
const ICONS={
  database:'<ellipse cx="12" cy="5.5" rx="8" ry="3"/><path d="M4 5.5v13c0 1.66 3.58 3 8 3s8-1.34 8-3v-13"/><path d="M4 12c0 1.66 3.58 3 8 3s8-1.34 8-3"/>',
  table:'<rect x="3" y="4" width="18" height="16" rx="2"/><path d="M3 9.5h18M3 14.75h18M9 9.5V20"/>',
  user:'<circle cx="12" cy="8" r="4"/><path d="M4 21c0-4.1 3.6-7 8-7s8 2.9 8 7"/>',
  users:'<circle cx="9" cy="8.5" r="3.5"/><path d="M2.5 20c0-3.6 2.9-6 6.5-6s6.5 2.4 6.5 6"/><path d="M15.5 5.2a3.5 3.5 0 0 1 0 6.6M18 14.4c2.1.8 3.5 2.8 3.5 5.6"/>',
  admin:'<circle cx="10" cy="7.5" r="3.75"/><path d="M3 20.5c0-3.8 3.1-6.5 7-6.5 1 0 1.9.2 2.7.5"/><path d="M18 12.5l3.75 1.4v2.8c0 2.3-1.6 3.9-3.75 4.8-2.15-.9-3.75-2.5-3.75-4.8v-2.8z"/>',
  'shield-check':'<path d="M12 2.75l7.5 3v5.5c0 4.6-3.1 8.4-7.5 10-4.4-1.6-7.5-5.4-7.5-10v-5.5z"/><path d="M8.75 12.25l2.25 2.25 4.25-4.5"/>',
  lock:'<rect x="4.5" y="10.5" width="15" height="10.5" rx="2"/><path d="M8 10.5V7a4 4 0 0 1 8 0v3.5M12 14.75v2"/>',
  key:'<circle cx="8" cy="15.5" r="4.5"/><path d="M11.2 12.3L20.5 3M16.5 7l3 3M14 9.5l2.25 2.25"/>',
  code:'<path d="M14 3H7a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V8z"/><path d="M14 3v5h5M10.25 12l-2.25 2.75 2.25 2.75M13.75 12l2.25 2.75-2.25 2.75"/>',
  proof:'<path d="M14 21H6a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h12a2 2 0 0 1 2 2v5"/><path d="M8 7.5h8M8 11.5h5"/><circle cx="17.5" cy="15" r="3.25"/><path d="M15.75 17.75L15.25 22l2.25-1.25L19.75 22l-.5-4.25"/>',
  check:'<path d="M4.5 12.5l5 5L19.5 7"/>',
  x:'<path d="M6 6l12 12M18 6L6 18"/>',
  warning:'<path d="M10.27 4.03a2 2 0 0 1 3.46 0l7.6 13.2a2 2 0 0 1-1.73 3H4.4a2 2 0 0 1-1.73-3z"/><path d="M12 9.5v4M12 17h0"/>',
  cpu:'<rect x="6" y="6" width="12" height="12" rx="1.75"/><rect x="9.5" y="9.5" width="5" height="5" rx=".5"/><path d="M9.5 2.5V6M14.5 2.5V6M9.5 18v3.5M14.5 18v3.5M2.5 9.5H6M2.5 14.5H6M18 9.5h3.5M18 14.5h3.5"/>',
  gpu:'<rect x="2.5" y="5" width="19" height="12" rx="2"/><circle cx="15" cy="11" r="3.25"/><path d="M15 11h0M6 8.75h3.5M6 13.25h3.5M6 17v3M9.5 17v3M13 17v3"/>',
  clock:'<circle cx="12" cy="13.5" r="7.75"/><path d="M12 9.5v4l2.75 2.25M9.5 2.5h5M12 2.5v3.25M18.5 6.25l1.5-1.5"/>',
  'chart-bars':'<path d="M3 20.5h18"/><rect x="5" y="12" width="3.5" height="8.5" rx=".75"/><rect x="10.25" y="6" width="3.5" height="14.5" rx=".75"/><rect x="15.5" y="9.5" width="3.5" height="11" rx=".75"/>',
  'chart-line':'<path d="M3.5 3.5v17h17"/><path d="M7.5 15.5l4-4.5 3 3 5-6.5"/>',
  layers:'<path d="M12 3l9 5-9 5-9-5z"/><path d="M3 12.5l9 5 9-5M3 16.75l9 5 9-5"/>',
  refresh:'<path d="M20 11.5A8 8 0 0 0 5.6 7.2L4 9"/><path d="M4 4.5V9h4.5M4 12.5a8 8 0 0 0 14.4 4.3L20 15"/><path d="M20 19.5V15h-4.5"/>',
  send:'<path d="M21 3L10.5 13.5"/><path d="M21 3l-6.5 18-4-7.5-7.5-4z"/>',
  arrow:'<path d="M4 12h16M14 6l6 6-6 6"/>',
  'eye-off':'<path d="M3 3l18 18"/><path d="M10.6 6.1A9.6 9.6 0 0 1 12 6c5.5 0 9 6 9 6a16.4 16.4 0 0 1-2.6 3.3M6.6 7.6C4.2 9.2 3 12 3 12s3.5 6 9 6a9 9 0 0 0 4.3-1.1M9.9 9.9a3 3 0 0 0 4.2 4.2"/>',
  globe:'<circle cx="12" cy="12" r="9"/><path d="M3 12h18M12 3c2.4 2.5 3.75 5.7 3.75 9S14.4 18.5 12 21c-2.4-2.5-3.75-5.7-3.75-9S9.6 5.5 12 3z"/>',
  news:'<path d="M4 5h12.5v14a2 2 0 0 0 2 2H6a2 2 0 0 1-2-2z"/><path d="M16.5 9H20v10a2 2 0 0 1-2 2M7.5 9h5.5M7.5 12.5h5.5M7.5 16h3.5"/>',
  sparkle:'<path d="M11 3c.6 4.3 2.7 6.4 7 7-4.3.6-6.4 2.7-7 7-.6-4.3-2.7-6.4-7-7 4.3-.6 6.4-2.7 7-7z"/><path d="M18.5 14.5c.3 1.6.9 2.2 2.5 2.5-1.6.3-2.2.9-2.5 2.5-.3-1.6-.9-2.2-2.5-2.5 1.6-.3 2.2-.9 2.5-2.5z"/>',
  robot:'<rect x="4" y="8" width="16" height="12" rx="3"/><path d="M12 4.5V8M9 13.5h0M15 13.5h0M9.5 17h5M1.75 13v3M22.25 13v3"/><circle cx="12" cy="3.5" r="1"/>',
  hourglass:'<path d="M6 2.75h12M6 21.25h12M7 2.75V6a5 5 0 0 0 2.4 4.3L12 12l2.6-1.7A5 5 0 0 0 17 6V2.75M7 21.25V18a5 5 0 0 1 2.4-4.3L12 12l2.6 1.7A5 5 0 0 1 17 18v3.25"/>',
  infinity:'<path d="M12 12c-2-2.6-3.6-4-5.4-4a4 4 0 0 0 0 8c1.8 0 3.4-1.4 5.4-4zm0 0c2 2.6 3.6 4 5.4 4a4 4 0 0 0 0-8c-1.8 0-3.4 1.4-5.4 4z"/>',
  search:'<circle cx="10.5" cy="10.5" r="6.5"/><path d="M15.25 15.25L21 21"/>',
  branch:'<circle cx="6" cy="5" r="2.25"/><circle cx="6" cy="19" r="2.25"/><circle cx="18" cy="6.5" r="2.25"/><path d="M6 7.25v9.5M18 8.75v1.5a3.5 3.5 0 0 1-3.5 3.5h-5A3.5 3.5 0 0 0 6 17.25"/>',
  terminal:'<rect x="3" y="4" width="18" height="16" rx="2"/><path d="M7 9.5l3 2.5-3 2.5M12.5 15H17"/>',
  'hard-drive':'<rect x="3" y="13" width="18" height="7.5" rx="2"/><path d="M5.25 13l2.2-7.2A2.5 2.5 0 0 1 9.8 4h4.4a2.5 2.5 0 0 1 2.4 1.8l2.2 7.2M7 16.75h0M10 16.75h0"/>',
  server:'<rect x="3.5" y="3.5" width="17" height="7" rx="1.75"/><rect x="3.5" y="13.5" width="17" height="7" rx="1.75"/><path d="M7 7h0M7 17h0M11 7h6M11 17h6"/>',
  scale:'<path d="M12 3.5V21M7.5 21h9M4.5 7h15"/><path d="M4.5 7L2 13.5a2.5 2.5 0 0 0 5 0zM19.5 7L17 13.5a2.5 2.5 0 0 0 5 0z"/>',
  expand:'<path d="M4 9V4h5M20 9V4h-5M4 15v5h5M20 15v5h-5M9 9L4 4M15 9l5-5M9 15l-5 5M15 15l5 5"/>',
  flask:'<path d="M9 3h6M10 3v6.2L4.6 18.5A1.75 1.75 0 0 0 6.1 21h11.8a1.75 1.75 0 0 0 1.5-2.5L14 9.2V3M7 15.5h10"/>',
  gear:'<circle cx="12" cy="12" r="3"/><circle cx="12" cy="12" r="6.75"/><path d="M12 2.75v2.5M12 18.75v2.5M2.75 12h2.5M18.75 12h2.5M5.46 5.46l1.77 1.77M16.77 16.77l1.77 1.77M5.46 18.54l1.77-1.77M16.77 7.23l1.77-1.77"/>',
  play:'<circle cx="12" cy="12" r="9"/><path d="M10 8.5l5.25 3.5L10 15.5z"/>',
  file:'<path d="M14 3H7a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V8z"/><path d="M14 3v5h5M8.75 13h6.5M8.75 16.5h4.5"/>'
};
const ICON_ATTRS='fill="none" stroke="currentColor" stroke-width="1.75" stroke-linecap="round" stroke-linejoin="round"';
const iconBody=name=>{if(!(name in ICONS))throw Error('Unknown icon: '+name);return ICONS[name];};
// HTML icon: icon('lock',{size:48,cls:'tone-green'}). Decorative (aria-hidden) unless a title is given.
const icon=(name,{size=40,cls='',title=''}={})=>`<svg class="icon ${cls}" viewBox="0 0 24 24" width="${size}" height="${size}" ${ICON_ATTRS} ${title?`role="img" aria-label="${esc(title)}"`:'aria-hidden="true"'}>${title?`<title>${esc(title)}</title>`:''}${iconBody(name)}</svg>`;
// Icon on a tinted disc: badge('gpu',{size:64,tone:'coral'}); tone ∈ green|mint|coral|gold|ink|muted.
const badge=(name,{size=64,tone='green',cls=''}={})=>`<span class="icon-badge badge-${tone} ${cls}" style="width:${size}px;height:${size}px">${icon(name,{size:Math.round(size*.56)})}</span>`;
// Icon inside a diagram SVG at (x,y) with a size in user units. cls lands on an outer <g>, so anim-* classes are safe there.
const iconAt=(name,x,y,size=48,cls='')=>`<g class="icon ${cls}"><g transform="translate(${x} ${y}) scale(${size/24})" ${ICON_ATTRS}>${iconBody(name)}</g></g>`;
// Stagger for auto entry animations: <rect class="anim-grow-x" ${delay(.3)}/> sets --d.
const delay=s=>`style="--d:${s}s"`;
// Logo <img>; the builder inlines each assets/… reference as a data URI.
const LOGOS={dark:'assets/jaydb2-logo.svg',light:'assets/jaydb2-logo-light.svg',mark:'assets/jaydb2-mark.svg','mark-light':'assets/jaydb2-mark-light.svg'};
const logo=(variant='dark',cls='')=>`<img class="deck-logo ${cls}" src="${LOGOS[variant]}" alt="JayDB2">`;
function admissionFigure(){return figure('Cliente envia programa e prova. Leis do administrador alimentam o verificador. Aceitação permite execução privada; rejeição não executa o programa.',
 box(465,0,440,95,'Administrador','Esquema e leis instaladas')+iconAt('admin',835,23,48,'tone-green')+edge('M700 95V155')+
 box(0,170,375,170,'Cliente','Programa + prova|Argumentos + credencial')+iconAt('user',311,186,44,'tone-green')+edge('M375 250H465')+
 `<path class="gate" d="M510 155H860L905 250L860 345H510L465 250Z"/>`+label(545,228,'Verificador','box-title')+label(545,271,'Prova e código exatos')+iconAt('shield-check',792,172,52,'tone-green')+
 step(1,edge('M905 220H1005V160H1045')+label(896,207,'Aceita','edge-label')+box(1045,105,350,145,'Execução privada','Sobre o estado atual','accept')+iconAt('play',1331,120,44,'tone-green anim-pop'))+
 step(2,edge('M905 285H1005V390H1045','deny')+label(892,322,'Rejeita','deny-label')+box(1045,325,350,115,'Sem execução','Estado preservado','reject')+iconAt('x',1335,340,40,'tone-coral anim-pop')),460);}
function transactionFigure(){return figure('Estado publicado vazio. Na proposta privada cria-se a nota, depois a entrada do diretório. Somente o par completo é publicado.',
 iconBox(0,100,280,205,'database','Publicado','Sem nota|Diretório vazio','','tone-muted')+
 step(1,`<rect class="private-zone" x="345" y="0" width="700" height="350" rx="10"/>`+iconAt('eye-off',368,13,34,'tone-muted')+label(414,40,'Proposta privada · invisível aos demais','box-title')+edge('M280 202H375')+
 iconBox(375,100,290,205,'file','Cria a nota','Nota n1|Diretório vazio','reject','tone-coral')+label(382,338,'Incompleto aqui','deny-label'))+
 step(2,edge('M665 202H725')+iconBox(725,100,290,205,'table','Atualiza a lista','Nota n1|Diretório inclui n1'))+
 step(3,edge('M1045 202H1120')+iconBox(1120,100,280,205,'database','Publicado','Nota n1|Diretório inclui n1','accept')+label(1120,345,'Commit: par completo','edge-label')),360);}
function rejectionFigure(){return figure('Dois controles independentes: ler Bob viola a lei de propriedade em um acesso; omitir o diretório viola o diretório exato na publicação. Ambos são recusados antes da execução.',
 iconBox(0,0,280,205,'code','Ler Bob','Alice lê bob/n7','','tone-coral')+rejectionLink(102)+
 iconBox(360,0,380,205,'lock','Propriedade','Permissão de leitura|não demonstrada','reject','tone-coral')+
 step(1,iconBox(0,255,280,205,'code','Omitir diretório','Cria n1 sem listar','','tone-coral')+rejectionLink(357)+
 iconBox(360,255,380,205,'table','Diretório exato','Consistência final|não demonstrada','reject','tone-coral')+
 label(0,522,'Admissão rejeitada. Estado preservado.','deny-label')),540,740);}

function llmFigure(){return figure('O usuário apresenta a intenção ao LLM. O gerador constrói programa e prova e fica fora da base de confiança. O verificador do banco confere as leis.',
 box(0,0,285,150,'Usuário','Intenção')+iconAt('user',217,18,44,'tone-green')+edge('M285 75H365')+
 box(365,0,480,170,'LLM + bibliotecas','Programa + prova')+iconAt('robot',777,18,44,'tone-coral')+
 label(389,137,'Gerador não confiável','deny-label')+
 step(1,edge('M605 170V240')+box(365,240,480,150,'Verificador do banco','Leis instaladas · T1','accept')+iconAt('shield-check',777,258,44,'tone-green anim-pop'))+
 step(2,edge('M365 340H150V215H470V172','deny')+label(165,290,'Rejeita:|corrige','deny-label')),400,850);}

function trustFigure(){return figure('Núcleo provado sob premissas. Camadas confiadas: T1 verificadores e vínculo, T2 compiladores e runtime, T3 trabalho físico do host.',
 `<rect class="trust-layer" x="0" y="0" width="1400" height="550" rx="9"/>`+label(28,50,'T3 · Host: estado atual, processos, registro e publicação exata','box-title')+iconAt('server',1322,20,44,'tone-green')+
 `<rect class="trust-layer" x="35" y="105" width="1330" height="415" rx="9"/>`+label(63,155,'T2 · Compilador e runtime: preservação do comportamento','box-title')+iconAt('cpu',1287,125,44,'tone-green')+
 `<rect class="trust-layer" x="70" y="210" width="1260" height="280" rx="9"/>`+label(98,260,'T1 · Verificadores, vínculo exato e auditoria das fontes','box-title')+iconAt('shield-check',1252,230,44,'tone-green')+
 `<rect class="proved-core" x="105" y="315" width="1190" height="145" rx="9"/>`+label(135,360,'Núcleo Bend · propriedades provadas sob premissas','box-title')+iconAt('proof',1217,335,48,'tone-ink')+
 label(135,405,'Admissão exata · leis em cada passo|Finalização válida · terminação lógica'),550);}

function gpuFigure(){return figure('O mesmo programa certificado usa CPU ou CUDA. CUDA mantém as obrigações e amplia T2 com runtime CUDA, NVRTC, driver, memória gerenciada e GPU.',
 box(0,120,475,240,'Programa + prova','Aceito pelos dois|verificadores antes|do código GPU')+iconAt('code',327,140,56,'tone-green')+iconAt('proof',395,140,56,'tone-green')+edge('M475 240H575V90H685')+
 box(685,0,715,180,'Backend CPU','Runtime Bend|Workers CPU')+iconAt('cpu',1320,20,60,'tone-green')+
 step(1,edge('M575 240V370H685')+box(685,270,715,230,'Backend CUDA','Trecho paralelo na GPU|T2 adicional: runtime CUDA, NVRTC,|driver, memória gerenciada e GPU','reject')+iconAt('gpu',1320,290,60,'tone-coral anim-pop'))+
 step(2,iconAt('shield-check',0,408,60,'tone-green anim-pop')+label(78,430,'Mesmas obrigações','box-title')+label(78,474,'e mesmo Gate/finalizador verificado')),510);}

function retryFigure(){return figure('Cliente envia pedido. Serviço publica voucher e recibo, mas a resposta se perde. Repetição idêntica e ainda autorizada recebe o resultado retido sem nova emissão.',
 label(40,35,'Cliente','box-title')+label(700,35,'Serviço de vouchers','box-title')+
 `<path class="lifeline" d="M155 65V440M890 65V440"/>`+
 edge('M155 100H890')+label(220,88,'Pedido: ID + entrada')+
 box(1000,80,395,120,'Publicação','Efeito + resultado retido')+`<path class="edge" d="M890 100H1000"/>`+
 step(1,`<path class="edge deny" d="M890 225H440" stroke-dasharray="10 8"/>`+label(465,209,'Resposta perdida','deny-label')+`<path class="lost" d="M420 208L452 240M452 208L420 240"/>`)+
 step(2,edge('M155 320H890')+label(220,304,'Repetição: mesmo ID e entrada')+
 edge('M890 415H155')+label(220,398,'Resultado retido, se ainda autorizado')+label(915,330,'Sem nova emissão','box-title')),460);}

function reuseChart(){
  const x=n=>335+Math.log10(n)*225;
  const rows=[['Chamada ordinária',value('OrdinaryReadMedianSeconds')*1000,pt(value('OrdinaryReadMedianSeconds'))+' s','#dc6e52'],['Preparação · uma vez',value('RegistrationReadVolatileMedianSeconds')*1000,pt(value('RegistrationReadVolatileMedianSeconds'))+' s','#a1b3a6'],['Chamada preparada',value('PreparedReadVolatileMedianMs'),pt(value('PreparedReadVolatileMedianMs'))+' ms','#087869']];
  return `<svg viewBox="0 0 1400 360" role="img" aria-label="Leitura ordinária: ${pt(value('OrdinaryReadMedianSeconds'))} segundos. Preparação única: ${pt(value('RegistrationReadVolatileMedianSeconds'))} segundos. Leitura preparada volátil: ${pt(value('PreparedReadVolatileMedianMs'))} milissegundos. Eixo logarítmico em milissegundos.">${[1,10,100,1000,10000].map(n=>`<line class="gridline" x1="${x(n)}" y1="8" x2="${x(n)}" y2="282"/><text class="tick" x="${x(n)}" y="316" text-anchor="middle">${pt(n,0)}</text>`).join('')}${rows.map(([label,n,labelValue,color],i)=>{const y=20+i*88;return `<text class="series-label" x="0" y="${y+33}">${label}</text><rect class="anim-grow-x" ${delay(.2+i*.35)} x="335" y="${y}" width="${x(n)-335}" height="50" rx="3" fill="${color}"/><text class="value anim-fade" ${delay(1+i*.35)} x="${x(n)+18}" y="${y+35}">${labelValue}</text>`;}).join('')}<text class="axis-label" x="785" y="354" text-anchor="middle">Latência (ms) · escala logarítmica</text></svg>`;
}
function sqlChart(){
  const names=['PostgreSQL','SQLite','JayDB2'];const colors=['#9aaea0','#b9c8b5','#087869'];
  const panels=[{title:'Leitura',values:[value('PostgresPointReadMedianMs'),value('SqlitePointReadMedianMs'),value('JayPointReadMedianMs')],ratio:value('JayPointReadOverPostgres')},{title:'Atualização durável',values:[value('PostgresPointUpdateMedianMs'),value('SqlitePointUpdateMedianMs'),value('JayPointUpdateMedianMs')],ratio:value('JayPointUpdateOverPostgres')}];
  return `<svg viewBox="0 0 1400 350" role="img" aria-label="Medianas de leitura e atualização em milissegundos para PostgreSQL, SQLite e JayDB2 preparado. Leitura JayDB2 cerca de ${pt(value('JayPointReadOverPostgres'),0)} vezes PostgreSQL; atualização cerca de ${pt(value('JayPointUpdateOverPostgres'),0)} vezes. ${pt(value('ScalingSmallRows'),0)} linhas, ${pt(value('ComparisonSamples'),0)} amostras por condição. Eixos logarítmicos.">${panels.map((p,j)=>{const offset=j*730;const x=n=>offset+210+(Math.log10(n)+3)*66;return `<text class="chart-title" x="${offset}" y="30">${p.title}</text>${[.001,.01,.1,1,10,100].map(n=>`<line class="gridline" x1="${x(n)}" y1="56" x2="${x(n)}" y2="262"/><text class="tick" x="${x(n)}" y="294" text-anchor="middle">${n<1?String(n).replace('.',','):n}</text>`).join('')}${p.values.map((n,i)=>{const y=72+i*66,jay=i===2;return `${iconAt('database',offset,y-1,32,jay?'tone-green':'tone-muted')}<text class="series-label${jay?' sql-jay':''}" x="${offset+44}" y="${y+24}">${names[i]}</text><rect class="anim-grow-x" ${delay(.2+j*.5+i*.15)} x="${offset+210}" y="${y}" height="34" rx="3" width="${x(n)-offset-210}" fill="${colors[i]}"/><text class="value anim-fade" ${delay(.9+j*.5+i*.15)} x="${x(n)+10}" y="${y+26}">${pt(n,3)}</text>${jay?`<g class="anim-pop" ${delay(1.5+j*.5)}><rect class="sql-ratio" x="${x(n)+pt(n,3).length*15+30}" y="${y-2}" width="86" height="38" rx="19"/><text class="sql-ratio-text" x="${x(n)+pt(n,3).length*15+73}" y="${y+26}" text-anchor="middle">${pt(p.ratio,0)}×</text></g>`:''}`;}).join('')}<text class="axis-label" x="${offset+375}" y="336" text-anchor="middle">Latência (ms) · escala logarítmica</text>`;}).join('')}</svg>`;
}
function scaleChart(){
  const series=window.JAYDB2_SCALING,cap=value('StateMaximumRows');
  const W=1030,left=78,right=1010,top=58,bottom=420,maxX=1500,maxY=60;
  const x=n=>left+n/maxX*(right-left),y=n=>bottom-n/maxY*(bottom-top);
  const colors=['#087869','#c15c42'];
  const mark=(i,cx,cy)=>i?`<rect x="${cx-7}" y="${cy-7}" width="14" height="14" fill="${colors[i]}" stroke="#f4f1e8" stroke-width="2"/>`:`<circle cx="${cx}" cy="${cy}" r="7" fill="${colors[i]}" stroke="#f4f1e8" stroke-width="2"/>`;
  let svg=[0,10,20,30,40,50,60].map(n=>`<line class="gridline" x1="${left}" y1="${y(n)}" x2="${right}" y2="${y(n)}"/><text class="tick" x="${left-16}" y="${y(n)+8}" text-anchor="end">${n}</text>`).join('');
  svg+=[10,300,600,900].map(n=>`<text class="tick" x="${x(n)}" y="${bottom+34}" text-anchor="middle">${pt(n,0)}</text>`).join('')+`<text class="tick escala-cap-tick" x="${x(cap)}" y="${bottom+34}" text-anchor="middle">${pt(cap,0)}</text>`;
  // Region above the configured state ceiling.
  svg+=`<g class="anim-fade" ${delay(2.1)}><rect class="escala-zone" x="${x(cap)}" y="${top}" width="${right-x(cap)}" height="${bottom-top}"/><line class="escala-cap" x1="${x(cap)}" y1="${top-6}" x2="${x(cap)}" y2="${bottom}"/>`+
    `<text class="escala-zone-title" x="${x(cap)+20}" y="${top+42}">Teto do estado</text><text class="escala-zone-text" x="${x(cap)+20}" y="${top+76}">${pt(value('StateLimitBytes'),0)} bytes</text><text class="escala-zone-text" x="${x(cap)+20}" y="${top+108}">= ${pt(cap,0)} linhas</text>`+
    `${iconAt('x',x(cap)+20,top+196,34,'tone-coral')}<text class="escala-zone-title escala-refused" x="${x(cap)+64}" y="${top+224}">Linha ${pt(value('StateFirstExcessRows'),0)}</text><text class="escala-zone-text" x="${x(cap)+20}" y="${top+262}">recusada;</text><text class="escala-zone-text" x="${x(cap)+20}" y="${top+294}">estado anterior</text><text class="escala-zone-text" x="${x(cap)+20}" y="${top+326}">preservado</text></g>`;
  series.forEach((s,i)=>{
    const pts=s.points,c=colors[i];if(!pts.length)return;
    svg+=`<polyline class="anim-draw" style="--d:${.2+i*.45}s;--dur:1.5s" points="${pts.map(p=>x(p.rows)+','+y(p.median_ms)).join(' ')}" fill="none" stroke="${c}" stroke-width="4" stroke-linejoin="round"/>`;
    svg+=pts.map(p=>`<g class="anim-pop" style="--d:${(.2+i*.45+1.5*p.rows/cap).toFixed(2)}s"><line x1="${x(p.rows)}" y1="${y(p.median_ms-p.lower_ms)}" x2="${x(p.rows)}" y2="${y(p.median_ms+p.upper_ms)}" stroke="${c}" stroke-width="2"/>${mark(i,x(p.rows),y(p.median_ms))}</g>`).join('');
    const last=pts[pts.length-1];
    svg+=`<text class="value anim-fade" x="${x(last.rows)-14}" y="${y(last.median_ms)-18}" text-anchor="end" fill="${c}" style="fill:${c};--d:${1.8+i*.45}s">${pt(last.median_ms,1)} ms</text>`;
  });
  if(series.length&&series[0].points.length>1){
    const a=series[0].points[0],b=series[0].points[series[0].points.length-1];
    const angle=Math.atan2(y(b.median_ms)-y(a.median_ms),x(b.rows)-x(a.rows))*180/Math.PI;
    const mx=x(550),my=y(a.median_ms+(b.median_ms-a.median_ms)*(550-a.rows)/(b.rows-a.rows))+40;
    svg+=`<g class="anim-fade" ${delay(1.6)}><text class="escala-trend" transform="translate(${mx} ${my}) rotate(${angle.toFixed(2)})" text-anchor="middle">cresce com o total de linhas</text></g>`;
  }
  const legend=`<line x1="${left+10}" y1="20" x2="${left+50}" y2="20" stroke="${colors[0]}" stroke-width="4"/>${mark(0,left+30,20)}<text class="legend-label" x="${left+62}" y="28">Leitura volátil</text><line x1="${left+290}" y1="20" x2="${left+330}" y2="20" stroke="${colors[1]}" stroke-width="4"/>${mark(1,left+310,20)}<text class="legend-label" x="${left+342}" y="28">Atualização durável</text>`;
  return `<svg viewBox="0 0 ${W} 500" role="img" aria-label="Latência cresce com o número total de linhas. Leitura volátil passa de ${pt(value('ScalingSmallVolatileReadMedianMs'))} para ${pt(value('ScalingMaximumVolatileReadMedianMs'))} milissegundos. Atualização durável passa de ${pt(value('ScalingSmallPersistentUpdateMedianMs'))} para ${pt(value('ScalingMaximumPersistentUpdateMedianMs'))} milissegundos. O teto de ${pt(value('StateLimitBytes'),0)} bytes comporta ${pt(cap,0)} linhas; a linha seguinte é recusada.">${legend}${svg}<text class="axis-label" x="${(left+right)/2}" y="${bottom+74}" text-anchor="middle">Total de linhas</text><text class="axis-label" transform="translate(18 ${(top+bottom)/2}) rotate(-90)" text-anchor="middle">Latência (ms)</text></svg>`;
}
function simulationTable(){
  const rows=window.JAYDB2_SIMULATION;
  const cell=c=>c.status==='measured'?pt(c.median_ms,3):c.status==='timeout'?`limite ${pt(c.timeout_s,0)} s`:'não executado';
  return `<table class="data-table compute-table"><thead><tr><th>Caminhos × passos</th><th>CPU-1</th><th>CPU-16</th><th>CUDA</th><th>PostgreSQL</th><th>SQLite</th></tr></thead><tbody>${rows.map(r=>`<tr><td>${pt(r.paths,0)} × ${pt(r.steps,0)}</td>${r.cells.map(c=>`<td>${cell(c)}</td>`).join('')}</tr>`).join('')}</tbody></table>`;
}
// Cancellation limit used by E6, read from the retained data (seconds).
// The walk formula of applications/simulation/Client.bend, for Alice's parameters in
// tests/service/test_simulation.py. Eight paths of 32 steps; every point is computed.
function simulationWalks(){
  const seed=123456789,drift=0,vol=250,depth=3,steps=32,start=1000000;
  return Array.from({length:1<<depth},(_,i)=>{
    let rng=(seed+Math.imul(i,747796405))>>>0,value=start;const path=[value];
    for(let n=0;n<steps;n++){rng=(Math.imul(rng,1664525)+1013904223)>>>0;value=(value+drift+(rng>>>16)%(2*vol+1)-vol)>>>0;path.push(value);}
    return path;});
}
function simulationWalkFigure(){
  const walks=simulationWalks(),start=1000000,steps=walks[0].length-1;
  const left=20,right=610,top=14,bottom=390,lo=Math.min(...walks.flat()),hi=Math.max(...walks.flat());
  const x=n=>left+n*(right-left)/steps,y=v=>bottom-(v-lo)/(hi-lo)*(bottom-top);
  const ends=walks.map(w=>w[steps]),above=ends.filter(v=>v>start).length;
  const lines=walks.map(w=>{const up=w[steps]>start,color=up?'#087869':'#8a9994';
    return `<polyline points="${w.map((v,n)=>x(n).toFixed(1)+','+y(v).toFixed(1)).join(' ')}" fill="none" stroke="${color}" stroke-width="2.5" stroke-linejoin="round"/><circle cx="${right}" cy="${y(w[steps]).toFixed(1)}" r="7" fill="${color}"/>`;}).join('');
  return `<svg class="walk-figure" viewBox="0 0 720 500" role="img" aria-label="Oito caminhadas aleatórias de 32 passos, todas a partir de 1.000.000; ${above} terminam acima do valor inicial."><line x1="${left}" y1="${y(start)}" x2="${right}" y2="${y(start)}" stroke="#b9852f" stroke-width="2" stroke-dasharray="8 6"/><text x="${right+18}" y="${y(start)+7}" font-size="20" fill="#8a5f16">1.000.000</text>${lines}<text x="${left}" y="430" font-size="20" fill="#637574">passo 0</text><text x="${right}" y="430" font-size="20" fill="#637574" text-anchor="end">passo ${steps}</text><text x="${left}" y="478" font-size="23" fill="#102f3b">Soma ${pt(ends.reduce((a,b)=>(a+b)>>>0,0),0)} · máximo ${pt(Math.max(...ends),0)} · ${above} acima · ${walks.length} caminhos</text></svg>`;
}
const simulationLimitS=()=>Math.max(...window.JAYDB2_SIMULATION.flatMap(r=>r.cells.filter(c=>c.status==='timeout').map(c=>c.timeout_s)));
function simulationChart(){
  const rows=window.JAYDB2_SIMULATION;
  const series=[
    {backend:'cpu-1',name:'CPU-1',color:'#087869',dash:'9 7',width:3,mark:'circle-open'},
    {backend:'cpu-16',name:'CPU-16',color:'#087869',dash:'',width:5,mark:'circle'},
    {backend:'cuda',name:'CUDA',color:'#d0703a',labelColor:'#a8521f',dash:'',width:5,mark:'square'},
    {backend:'postgresql',name:'PostgreSQL',color:'#6b7c76',dash:'',width:3,mark:'diamond'},
    {backend:'sqlite',name:'SQLite',color:'#6b7c76',dash:'12 6',width:3,mark:'triangle'}
  ];
  const left=120,right=1150,top=70,bottom=350,lo=Math.log10(0.03),hi=Math.log10(20000);
  const x=i=>left+70+i*(right-left-140)/(rows.length-1);
  const y=v=>bottom-(Math.log10(v)-lo)/(hi-lo)*(bottom-top);
  const limitMs=1000*Math.max(...rows.flatMap(r=>r.cells.filter(c=>c.status==='timeout').map(c=>c.timeout_s)),10);
  const marker=(m,cx,cy,color,label)=>{const t=`<title>${label}</title>`;
    if(m==='circle')return `<circle cx="${cx}" cy="${cy}" r="8" fill="${color}" stroke="#f4f1e8" stroke-width="2">${t}</circle>`;
    if(m==='circle-open')return `<circle cx="${cx}" cy="${cy}" r="7" fill="#f4f1e8" stroke="${color}" stroke-width="3">${t}</circle>`;
    if(m==='square')return `<rect x="${cx-8}" y="${cy-8}" width="16" height="16" fill="${color}" stroke="#f4f1e8" stroke-width="2">${t}</rect>`;
    if(m==='diamond')return `<path d="M${cx} ${cy-10}L${cx+10} ${cy}L${cx} ${cy+10}L${cx-10} ${cy}Z" fill="${color}" stroke="#f4f1e8" stroke-width="2">${t}</path>`;
    return `<path d="M${cx} ${cy-10}L${cx+10} ${cy+8}L${cx-10} ${cy+8}Z" fill="${color}" stroke="#f4f1e8" stroke-width="2">${t}</path>`;};
  const ticks=[0.1,1,10,100,1000,10000];
  let svg=ticks.map(n=>`<line class="gridline" x1="${left}" y1="${y(n)}" x2="${right}" y2="${y(n)}"/><text class="tick" x="${left-16}" y="${y(n)+7}" text-anchor="end">${n<1?pt(n,1):pt(n,0)}</text>`).join('');
  svg+=`<line x1="${left}" y1="${y(limitMs)}" x2="${right}" y2="${y(limitMs)}" stroke="#b24a32" stroke-width="2" stroke-dasharray="3 6"/><text class="tick" x="${right+14}" y="${y(limitMs)+7}" fill="#b24a32" style="fill:#b24a32">limite ${pt(limitMs/1000,0)} s</text>`;
  svg+=rows.map((r,i)=>`<text class="tick" x="${x(i)}" y="${bottom+36}" text-anchor="middle">${pt(r.paths,0)} × ${pt(r.steps,0)}</text>`).join('');
  const ends=[];
  for(const s of series){
    const pts=rows.map((r,i)=>{const c=r.cells.find(c=>c.backend===s.backend);return {i,c};}).filter(p=>p.c&&p.c.status!=='not run');
    const measured=pts.filter(p=>p.c.status==='measured');
    // Entry animation: solid lines draw left to right, dashed lines fade (a dash pattern cannot be drawn), points pop column by column.
    svg+=`<polyline class="${s.dash?'anim-fade':'anim-draw'}" style="--d:.25s;--dur:${s.dash?'1.4s':'1.6s'}" points="${measured.map(p=>x(p.i)+','+y(p.c.median_ms)).join(' ')}" fill="none" stroke="${s.color}" stroke-width="${s.width}" ${s.dash?`stroke-dasharray="${s.dash}"`:''}/>`;
    const timeout=pts.find(p=>p.c.status==='timeout');
    if(timeout&&measured.length){const last=measured[measured.length-1];
      const cx=x(timeout.i),cy=y(limitMs),td=`style="--d:${(.4+timeout.i*.45).toFixed(2)}s"`;
      svg+=`<g class="anim-fade" ${td}><line x1="${x(last.i)}" y1="${y(last.c.median_ms)}" x2="${cx}" y2="${cy}" stroke="${s.color}" stroke-width="2" stroke-opacity=".55" stroke-dasharray="1 7" stroke-linecap="round"/></g>`;
      svg+=`<g class="anim-pop" ${td}><path d="M${cx-9} ${cy-9}L${cx+9} ${cy+9}M${cx+9} ${cy-9}L${cx-9} ${cy+9}" stroke="${s.color}" stroke-width="4"><title>${s.name}: limite de ${pt(timeout.c.timeout_s,0)} s</title></path></g>`;}
    svg+=measured.map(p=>`<g class="anim-pop" style="--d:${(.3+p.i*.45).toFixed(2)}s">${marker(s.mark,x(p.i),y(p.c.median_ms),s.color,`${s.name}, ${pt(rows[p.i].paths,0)} × ${pt(rows[p.i].steps,0)}: ${pt(p.c.median_ms,3)} ms`)}</g>`).join('');
    if(measured.length&&measured[measured.length-1].i===rows.length-1){const v=measured[measured.length-1].c.median_ms;ends.push({s,v,yy:y(v)});}
  }
  ends.sort((a,b)=>a.yy-b.yy);
  for(let k=1;k<ends.length;k++)if(ends[k].yy-ends[k-1].yy<30)ends[k].yy=ends[k-1].yy+30;
  // End labels carry the series marker and color (text uses a darker shade where needed for contrast).
  svg+=ends.map(e=>`<g class="anim-fade" style="--d:1.9s">${marker(e.s.mark,right+24,e.yy,e.s.color,e.s.name)}<text class="series-label" x="${right+42}" y="${e.yy+8}" style="fill:${e.s.labelColor||e.s.color}">${e.s.name} · ${pt(e.v,0)} ms</text></g>`).join('');
  const legend=series.map((s,k)=>{const lx=left+k*205;return `<line x1="${lx}" y1="18" x2="${lx+44}" y2="18" stroke="${s.color}" stroke-width="${s.width}" ${s.dash?`stroke-dasharray="${s.dash}"`:''}/>${marker(s.mark,lx+22,18,s.color,s.name)}<text class="legend-label" x="${lx+56}" y="26">${s.name}</text>`;}).join('');
  const label=rows.map(r=>`${pt(r.paths,0)} × ${pt(r.steps,0)}: `+r.cells.map(c=>`${c.backend} ${c.status==='measured'?pt(c.median_ms,1)+' ms':c.status==='timeout'?'limite':'não executado'}`).join(', ')).join('; ');
  return `<svg viewBox="0 0 1400 430" role="img" aria-label="Medianas de chamadas completas em milissegundos, eixo logarítmico. ${label}.">${legend}${svg}<text class="axis-label" x="${(left+right)/2}" y="${bottom+70}" text-anchor="middle">Caminhos × passos</text><text class="axis-label" transform="translate(30 ${(top+bottom)/2}) rotate(-90)" text-anchor="middle">ms · escala log</text></svg>`;
}
// ── Group 1 helpers ──
// Diagram box with a line icon above its title (admission, transaction and rejection figures).
const iconBox=(x,y,w,h,name,title,lines='',kind='',tone='tone-green')=>`<rect class="box ${kind}" x="${x}" y="${y}" width="${w}" height="${h}" rx="8"/>${iconAt(name,x+24,y+22,40,tone)}${label(x+24,y+100,title,'box-title')}${lines?label(x+24,y+142,lines):''}`;
// Coral arrow from a failing program to the obligation it cannot prove, with an ✗ marker.
const rejectionLink=y=>edge(`M280 ${y}H358`,'deny')+`<g class="anim-pop"><circle class="rejeicoes-mark" cx="317" cy="${y}" r="17"/>${iconAt('x',307,y-10,20,'tone-coral')}</g>`;
// Slide contexto: drawn visual for the AI-assistant card (assistant → code → data).
function contextoAiVisual(){
  const codeLines=[[0,150],[22,110],[22,170],[0,90],[22,130]];
  return `<svg class="contexto-ai" viewBox="0 0 624 210" role="img" aria-label="Um assistente de IA produz código, e o código lê e altera tabelas de dados."><rect width="624" height="210" rx="4" fill="#102f3b"/>`+
  `<g class="anim-pop" ${delay(.2)}><circle cx="112" cy="105" r="62" fill="#173f4a"/>${iconAt('robot',72,65,80,'tone-mint')}</g>`+
  `<path class="anim-draw" ${delay(.45)} d="M186 105H226" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round"/><path class="anim-fade" ${delay(.8)} d="M222 94L236 105L222 116" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round" stroke-linejoin="round"/>`+
  `<g class="anim-fade-up" ${delay(.55)}><rect x="252" y="38" width="196" height="134" rx="8" fill="#f4f1e8"/><path d="M270 60l-10 10 10 10" stroke="#087869" stroke-width="3.5" fill="none" stroke-linecap="round" stroke-linejoin="round"/>`+
  codeLines.map(([dx,w],i)=>`<rect class="anim-grow-x" ${delay(.75+i*.12)} x="${288+dx}" y="${60+i*21}" width="${Math.min(w,140-dx)}" height="8" rx="4" fill="${i===2?'#e9ba68':'#9fb3ad'}"/>`).join('')+`</g>`+
  `<path class="anim-draw" ${delay(1.2)} d="M462 105H502" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round"/><path class="anim-fade" ${delay(1.5)} d="M498 94L512 105L498 116" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round" stroke-linejoin="round"/>`+
  `<g class="anim-pop" ${delay(1.45)}>${iconAt('database',526,63,84,'tone-mint')}</g></svg>`;
}
// Slide o-que-e: one row of the overview list; n matches a numbered pin on the illustration.
const oqueeRow=(n,name,title,text,d)=>`<li class="anim-fade-up" ${delay(d)}><span class="oquee-badge">${badge(name,{size:72,tone:'green'})}<b>${n}</b></span><div><strong>${title}</strong><span>${text}</span></div></li>`;
const oqueePin=(n,x,y,d)=>`<span class="oquee-pin" style="left:${x}%;top:${y}%"><b class="anim-pop" ${delay(d)}>${n}</b></span>`;
// Slide leis: one law card with an allowed and a refused example and when the law is checked.
const leisCard=(name,title,rule,ok,no,when,whenIcon,whenCls)=>`<article class="leis-card"><header>${badge(name,{size:56,tone:'green'})}<h3>${title}</h3></header><p class="leis-rule">${rule}</p><ul class="leis-examples"><li>${icon('check',{size:30,cls:'tone-green'})}<span>${ok}</span></li><li>${icon('x',{size:30,cls:'tone-coral'})}<span>${no}</span></li></ul><footer class="leis-when ${whenCls}">${icon(whenIcon,{size:30})}<span>${when}</span></footer></article>`;
// ── Group 2 helpers ──
// Slide metodo: one small pictogram per research question, drawn on a 420×140 grid.
function metodoPictogram(n){
  const pic=body=>`<svg class="metodo-pic" viewBox="0 0 420 160" role="presentation" aria-hidden="true">${body}</svg>`;
  if(n===1)return pic(
    iconAt('proof',6,46,68,'tone-green anim-fade-up')+
    `<path class="metodo-link anim-draw" ${delay(.35)} d="M80 80H116M184 80H218"/>`+
    `<g class="anim-pop" ${delay(.55)}><circle class="metodo-seal" cx="150" cy="80" r="33"/></g>`+iconAt('lock',131,61,38,'tone-ink anim-pop')+
    iconAt('code',222,46,68,'tone-green anim-fade-up')+
    `<path class="metodo-flow anim-draw" ${delay(.75)} d="M298 80H334"/><path class="metodo-tip anim-fade" ${delay(1.1)} d="M326 69L338 80L326 91"/>`+
    iconAt('play',344,46,68,'tone-green anim-fade-up'));
  if(n===2)return pic(
    `<path class="metodo-line anim-draw" d="M10 116H296"/>`+
    [34,108,182,256].map((x,i)=>`<g class="anim-pop" ${delay(.25+i*.15)}><circle class="metodo-dot" cx="${x}" cy="116" r="11"/></g>${iconAt('shield-check',x-21,40,42,'tone-green anim-fade-up')}`).join('')+
    `<path class="metodo-flow anim-draw" ${delay(.9)} d="M296 116H310"/>`+
    `<g class="anim-pop" ${delay(1.05)}><rect class="metodo-final" x="312" y="34" width="100" height="100" rx="14"/></g>`+iconAt('database',331,53,62,'tone-ink anim-pop'));
  return pic(
    `<path class="metodo-line" d="M12 142H196"/>`+
    [[26,74],[80,112],[134,50]].map(([x,h],i)=>`<rect class="metodo-bar anim-grow-y" ${delay(.2+i*.15)} x="${x}" y="${140-h}" width="40" height="${h}" rx="4"/>`).join('')+
    iconAt('clock',218,40,76,'tone-green anim-fade-up')+iconAt('gpu',318,38,86,'tone-coral anim-pop'));
}
// Slide arquitetura: stage card with an icon, a title and short lines; tag adds a trust-layer chip.
const arqCard=(x,y,w,h,name,title,lines,{kind='',tag=''}={})=>
  `<rect class="box ${kind}" x="${x}" y="${y}" width="${w}" height="${h}" rx="10"/>`+
  iconAt(name,x+24,y+22,44,'tone-green')+
  label(x+82,y+56,title,'box-title')+(lines?label(x+24,y+104,lines):'')+
  (tag?`<rect class="arq-chip" x="${x+w-78}" y="${y+18}" width="60" height="38" rx="19"/><text class="arq-chip-text" x="${x+w-48}" y="${y+46}" text-anchor="middle">${tag}</text>`:'');
function arquiteturaFigure(){return figure('Admissão: Node prepara o Book com programa e prova; Bend e BendTT (T1) verificam o mesmo Book; a compilação nativa transforma esse Book em executável, e selos e hashes ligam o executável ao Book verificado (T1). Execução a cada chamada: o worker Bend, com funções provadas e execução nativa sob T2, autentica, interpreta e finaliza; o host Rust executa a decisão Commit ou Keep sobre o estado publicado.',
 label(0,26,'ADMISSÃO · PROGRAMA + PROVA DO CLIENTE','arq-lane')+
 `<g class="anim-fade-up">${arqCard(0,44,420,160,'terminal','Node prepara','stage.mjs monta o Book|com programa e prova')}</g>`+
 `<path class="edge anim-draw" ${delay(.3)} d="M420 124H482" marker-end="url(#flow-tip)"/>`+
 `<g class="anim-fade-up" ${delay(.45)}>${arqCard(490,44,420,160,'shield-check','Bend + BendTT','dois verificadores|checam o mesmo Book',{tag:'T1'})}</g>`+
 step(1,`<path class="edge anim-draw" d="M910 124H972" marker-end="url(#flow-tip)"/>`+
  `<g class="anim-fade-up" ${delay(.2)}>${arqCard(980,44,420,160,'cpu','Compilação','o mesmo Book vira|C e executável (Clang)',{tag:'T2'})}</g>`+
  `<g class="anim-fade-up" ${delay(.6)}><path class="arq-bind-link" d="M700 204V224M1190 204V224"/><rect class="arq-bind" x="490" y="224" width="910" height="66" rx="10"/>`+
  `<text class="arq-bind-text" x="566" y="267">Selos e hashes ligam o executável ao Book verificado</text>`+
  `<rect class="arq-chip" x="1322" y="238" width="60" height="38" rx="19"/><text class="arq-chip-text" x="1352" y="266" text-anchor="middle">T1</text></g>`+
  iconAt('lock',512,237,40,'tone-ink anim-pop'))+
 step(2,`<path class="edge anim-draw" d="M600 290V334" marker-end="url(#flow-tip)"/>`+label(624,322,'executável liberado','edge-label anim-fade')+
  label(0,322,'EXECUÇÃO · CADA CHAMADA','arq-lane anim-fade')+
  `<g class="anim-fade-up" ${delay(.25)}>${arqCard(0,342,620,236,'gear','Worker Bend verificado','',{kind:'accept',tag:'T2'})}`+
  [['Gate','autentica e inicia o programa'],['Interpretador','executa cada ação'],['Finalizador','decide Commit ou Keep']].map(([t,d],i)=>
   `<text class="arq-part" x="24" y="${436+i*38}"><tspan class="arq-part-name">${t}</tspan><tspan dx="12">${d}</tspan></text>`).join('')+
  `<path class="arq-trust-rule" d="M24 530H596"/>${iconAt('proof',24,540,28,'tone-green')}<text class="arq-trust" x="62" y="563">funções provadas · execução nativa sob T2</text></g>`)+
 step(3,`<path class="edge anim-draw" d="M620 460H682" marker-end="url(#flow-tip)"/>`+
  `<g class="anim-fade-up" ${delay(.2)}>${arqCard(690,342,340,236,'server','Host Rust','executa a decisão|Commit: publica|Keep: preserva',{tag:'T3'})}</g>`+
  `<path class="edge anim-draw" ${delay(.5)} d="M1030 460H1092" marker-end="url(#flow-tip)"/>`+
  `<g class="anim-fade-up" ${delay(.65)}>${arqCard(1100,342,300,236,'database','Estado','publicado; base|da próxima chamada')}</g>`),580);}
// Slide aplicacoes: one card per application.
function aplicacaoCard([name,iconName,what,access,publish,invalid],i){
  return `<section class="aplic-card anim-fade-up" ${delay(.1+i*.15)}><header>${badge(iconName,{size:56,tone:'mint'})}<div><h3>${name}</h3><p class="aplic-what">${what}</p></div></header>`+
  `<div class="aplic-rules"><div><p class="aplic-label">${icon('shield-check',{size:26,cls:'tone-green'})}Em cada acesso</p><p>${access}</p></div><div><p class="aplic-label">${icon('database',{size:26,cls:'tone-green'})}Ao publicar</p><p>${publish}</p></div></div>`+
  `<p class="aplic-invalid">${icon('x',{size:26,cls:'tone-coral'})}<span><strong>Rejeitada:</strong> ${invalid}</span></p></section>`;
}
// Slide evidencia: three complementary kinds of correctness evidence.
const evidenciaStat=(n,text)=>`<div class="evid-stat"><span class="evid-number">${pt(n,0)}</span><span class="evid-stat-label">${text}</span></div>`;
const evidenciaCheck=text=>`<li>${icon('check',{size:26,cls:'tone-green'})}${text}</li>`;
function evidenciaCard(step,{iconName,tone,title,question,text,body,checker,checkerIcon}){
  return `<section class="evid-card evid-${tone}${step?' fragment':''}" ${step?`data-step="${step}"`:''}><div class="anim-fade-up"><header>${badge(iconName,{size:56,tone})}<h3>${title}</h3></header><p class="evid-question">${question}</p><p class="evid-text">${text}</p></div><div class="evid-body anim-fade-up" ${delay(.25)}>${body}</div><p class="evid-checker">${icon(checkerIcon,{size:28,cls:'tone-muted'})}${checker}</p></section>`;
}
// ── Group 3 helpers ──
// Reuse slide: prepare once (check + compile), then many calls with current credential and arguments.
function reuseFlow(){
  const disc=(cx,cy,r,name,fill)=>`<circle cx="${cx}" cy="${cy}" r="${r}" fill="${fill}"/>${iconAt(name,cx-r*.58,cy-r*.58,r*1.16,'tone-green')}`;
  const calls=[0,1,2,3].map(k=>`<g class="anim-pop" ${delay(1.05+k*.15)}>${disc(1052+k*80,62,31,'key','#b4e6c8')}</g>`).join('');
  return figure('Preparar uma vez: verificar e compilar. Depois, cada chamada reutiliza o programa admitido com nova credencial e argumentos.',
    `<g class="anim-fade-up" ${delay(.05)}>${disc(46,62,46,'proof','#d8edda')}<text class="box-title" x="116" y="54">Preparar uma vez</text><text x="116" y="94">verifica e compila</text></g>`+
    `<g class="anim-fade" ${delay(.4)}>${edge('M420 62H520')}</g>`+
    `<g class="anim-fade-up" ${delay(.55)}>${disc(586,62,46,'code','#d8edda')}<text class="box-title" x="656" y="54">Programa admitido</text><text x="656" y="94">sem nova checagem</text></g>`+
    `<g class="anim-fade" ${delay(.9)}>${edge('M940 62H1004')}</g>`+calls+
    `<g class="anim-fade" ${delay(1.7)}><text class="reuso-dots" x="1366" y="72" text-anchor="middle">…</text><text x="1021" y="138">nova credencial e argumentos</text></g>`,150,1400);
}
// Scale slide pictogram: reading one key still processes every row of the stored state.
function scalePictogram(){
  const rows=[...Array(8)].map((_,k)=>`<rect x="14" y="${16+k*34}" width="272" height="24" rx="4" class="${k===2?'escala-row-key':'escala-row'}"/>`).join('');
  return `<div class="escala-picto"><p class="escala-picto-title">${badge('key',{size:56,tone:'green'})}<span>Ler 1 chave</span></p><svg viewBox="0 0 300 300" aria-hidden="true">${rows}${iconAt('key',250,82,28,'tone-ink')}<rect class="escala-scan" x="4" y="9" width="292" height="38" rx="7"/><rect class="escala-frame anim-draw" style="--d:2s;--dur:1s" x="3" y="4" width="294" height="286" rx="10"/></svg><p class="escala-picto-text">processa o estado inteiro</p><p class="escala-picto-note">Com ${pt(value('StateMaximumRows'),0)} linhas: 1ª chave ${pt(value('ScalingFirstKeyLargeMs'),1)} ms, última ${pt(value('ScalingMaximumVolatileReadMedianMs'),1)} ms</p><p class="escala-picto-why">${icon('arrow',{size:28,cls:'tone-green'})}<span>Mesmo custo: a posição da chave não muda o tempo.</span></p></div>`;
}
// Limitations paired with next steps; the first pair is visible, the others are revealed one per step.
function limitsPairs(){
  const pairs=[
    ['database','Estado completo em cada operação','O custo cresce com as linhas; o teto de estado é compartilhado.','search','Reduzir o trabalho sobre o estado','Outras representações, capacidade por usuário, workers GPU persistentes.'],
    ['cpu','Base de confiança e falhas','T1–T3 confiados, CUDA quando ativado; sem prova geral de recuperação.','shield-check','Ampliar as garantias formais','Garantias do host e recuperação após falhas.'],
    ['file','Políticas fixas','Mudanças de política e recertificação não foram avaliadas.','refresh','Mudar políticas com segurança','Recertificar os programas preparados afetados.'],
    ['flask','Avaliação restrita','Uma máquina, execução serial, pedidos já conhecidos.','robot','Gerar para pedidos inéditos','Medir aceitação, correções e esforço humano.']
  ];
  const cell=(ic,tone,t,l)=>`${badge(ic,{size:56,tone})}<div><strong>${t}</strong><span>${l}</span></div>`;
  return `<div class="limites-grid"><div class="limites-heads"><div class="limites-head limites-head-limit">Limitação</div><div></div><div class="limites-head limites-head-next">Próximo passo</div></div>${pairs.map(([il,tl,ll,in_,tn,ln],k)=>{const row=`<div class="limites-cell limites-limit anim-fade-up">${cell(il,'coral',tl,ll)}</div><div class="limites-arrow anim-grow-x" ${delay(.35)}>${icon('arrow',{size:46,cls:'tone-green'})}</div><div class="limites-cell limites-next anim-fade-up" ${delay(.6)}>${cell(in_,'green',tn,ln)}</div>`;return k?`<div class="limites-row fragment" data-step="${k}">${row}</div>`:`<div class="limites-row">${row}</div>`;}).join('')}</div>`;
}
// Conclusion statements fade up one after another on entry.
function closingStatements(){
  const items=[
    ['proof','green','Pergunta.','Um programa pode chegar ao banco com a prova das regras que precisa respeitar, para o banco verificá-la antes de executá-lo?'],
    ['database','green','Construção.','Um serviço executável em que a prova fica ligada ao código exato que roda.'],
    ['flask','green','Evidência.','Quatro aplicações exercitam acesso, três delas também consistência; variantes inválidas são recusadas; custo, reuso e CUDA foram medidos.'],
    ['warning','gold','Limite.','As garantias dependem da base de confiança T1–T3, e operações pontuais são mais lentas que em SQL.']
  ];
  return `<div class="conclusao-points">${items.map(([ic,tone,lead,text],i)=>`<div class="conclusao-point anim-fade-up" ${delay(.35+i*.4)}>${icon(ic,{size:46,cls:'tone-'+tone})}<p><strong>${lead}</strong> ${text}</p></div>`).join('')}</div>`;
}
// ── Bend slide helpers ──
// Slide bend: simplified flag for the creator's country (decorative).
const bendFlag=()=>`<svg class="bend-flag" viewBox="0 0 70 49" aria-hidden="true"><rect width="70" height="49" rx="4" fill="#009c3b"/><path d="M35 6L64 24.5L35 43L6 24.5Z" fill="#ffdf00"/><circle cx="35" cy="24.5" r="11.5" fill="#002776"/><path d="M24 22.5Q35 19 46 26" stroke="#fff" stroke-width="2.4" fill="none"/></svg>`;
// Slide bend: three dated milestones on a line that draws on entry.
function bendTimeline(){
 const pts=[[24,'mai. 2024','Bend 1','paralelismo automático em CPU e GPU','muted'],[500,'set. 2026','Bend 2','nova linguagem, com provas','green'],[976,'out. 2026','Bend 2.0.39','versão usada neste trabalho','green']];
 return `<svg class="bend-timeline" viewBox="0 0 1412 128" role="img" aria-label="Linha do tempo: Bend 1 em maio de 2024; Bend 2 em setembro de 2026; versão 2.0.39, usada no trabalho, em outubro de 2026.">`+
  `<path class="anim-draw" d="M24 24H1388" stroke="#a3b3a8" stroke-width="3" fill="none" style="--dur:1.1s"/>`+
  pts.map(([x,date,name,desc,tone],i)=>`<g class="anim-fade-up" ${delay(.25+i*.3)}><circle cx="${x}" cy="24" r="${i?13:11}" fill="${tone==='muted'?'#f4f1e8':'#087869'}" stroke="${tone==='muted'?'#637574':'#087869'}" stroke-width="3"/>`+
   `<text x="${x}" y="76"><tspan class="bend-tl-date">${esc(date)}</tspan><tspan dx="16" class="bend-tl-name">${esc(name)}</tspan></text>`+
   desc.split('|').map((t,j)=>`<text x="${x}" y="${112+j*31}" class="bend-tl-desc">${esc(t)}</text>`).join('')+`</g>`).join('')+`</svg>`;
}
// Slide bend: a law and its proof from the Bend 2.0.39 guide (comments translated; {…} elides one term).
const bendCode=()=>{
 const k=w=>`<b class="bend-kw">${w}</b>`, c=t=>`<i class="bend-cm">${t}</i>`;
 return [c('# LEI DE ACESSO (aplicação de notas)'),c('# a chave "alice/…" pertence a alice'),`${k('def')} ReadScope(admin, id, key):`,`  ${k('match')} admin:`,`    ${k('case')} True{}:  Unit  ${c('# admin lê tudo')}`,`    ${k('case')} False{}:`,`      {key_owner(key) == id}`,'',`${k('def')} Allowed(ctx, op):`,`  ${k('match')} op:`,`    ${k('case')} ReadCell{table, k, c}:`,`      ReadScope(admin(ctx), ctx.id, k)`].join('\n');
};
const bendRow=(name,title,text)=>`<li>${badge(name,{size:56,tone:'green'})}<div><strong>${title}</strong><span>${text}</span></div></li>`;
// Slide contexto: an API answering a request without a login and leaking table rows.
function contextoApiVisual(){
  const rows=[0,1,2,3];
  return `<svg class="contexto-ai" viewBox="0 0 624 210" role="img" aria-label="Qualquer pessoa na internet consulta uma API sem login, e a API devolve linhas de tabelas de clientes."><rect width="624" height="210" rx="4" fill="#102f3b"/>`+
  `<g class="anim-pop" ${delay(.2)}><circle cx="96" cy="105" r="56" fill="#173f4a"/>${iconAt('globe',62,71,68,'tone-mint')}</g>`+
  `<text x="96" y="194" text-anchor="middle" font-size="17" fill="#b3c8c6" font-family="DeckInter,Arial,sans-serif">sem login</text>`+
  `<path class="anim-draw" ${delay(.45)} d="M166 92H230" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round"/><path class="anim-fade" ${delay(.8)} d="M226 81L240 92L226 103" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round" stroke-linejoin="round"/>`+
  `<g class="anim-fade-up" ${delay(.55)}><rect x="254" y="44" width="150" height="122" rx="10" fill="#f4f1e8"/><text x="329" y="84" text-anchor="middle" font-size="22" font-weight="600" fill="#102f3b" font-family="'DejaVu Sans Mono','Courier New',monospace">/api</text>`+
  `<g transform="translate(305 98)"><rect x="0" y="16" width="48" height="36" rx="6" fill="none" stroke="#dc6e52" stroke-width="4"/><path d="M10 16V8a14 14 0 0 1 27-5" fill="none" stroke="#dc6e52" stroke-width="4" stroke-linecap="round"/><circle cx="24" cy="34" r="4" fill="#dc6e52"/></g></g>`+
  `<path class="anim-draw" ${delay(1.1)} d="M418 105H470" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round"/><path class="anim-fade" ${delay(1.4)} d="M466 94L480 105L466 116" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round" stroke-linejoin="round"/>`+
  rows.map(i=>`<g class="anim-fade-up" ${delay(1.4+i*.15)}><rect x="496" y="${46+i*31}" width="104" height="22" rx="4" fill="${i%2?'#e9ba68':'#f2a48c'}"/><rect x="506" y="${54+i*31}" width="${40+(i%3)*14}" height="6" rx="3" fill="#102f3b" opacity=".55"/></g>`).join('')+`</svg>`;
}
// Slide contexto: attackers and defenders, both with AI, in a loop that never ends.
function contextoRaceVisual(){
  const T=(x,y,t,c)=>`<text x="${x}" y="${y}" text-anchor="middle" font-size="17" fill="${c}" font-family="DeckInter,Arial,sans-serif">${t}</text>`;
  return `<svg class="contexto-ai" viewBox="0 0 624 210" role="img" aria-label="Atacantes com IA encontram falhas e defensores com IA corrigem, num ciclo sem fim."><rect width="624" height="210" rx="4" fill="#102f3b"/>`+
  `<g class="anim-pop" ${delay(.2)}><circle cx="110" cy="96" r="58" fill="#3a2a2a"/>${iconAt('robot',72,58,76,'tone-coral')}</g>`+T(110,190,'atacante: acha falha','#f2a48c')+
  `<g class="anim-pop" ${delay(.5)}><circle cx="514" cy="96" r="58" fill="#173f4a"/>${iconAt('robot',476,58,76,'tone-mint')}</g>`+T(514,190,'defensor: corrige','#b4e6c8')+
  `<path class="anim-draw" ${delay(.8)} d="M190 70C260 22 364 22 434 70" stroke="#f2a48c" stroke-width="4" fill="none" stroke-linecap="round"/><path class="anim-fade" ${delay(1.6)} d="M420 56L436 72L414 76" stroke="#f2a48c" stroke-width="4" fill="none" stroke-linecap="round" stroke-linejoin="round"/>`+
  `<path class="anim-draw" ${delay(1.2)} d="M434 124C364 172 260 172 190 124" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round"/><path class="anim-fade" ${delay(2)} d="M204 138L188 122L210 118" stroke="#b4e6c8" stroke-width="4" fill="none" stroke-linecap="round" stroke-linejoin="round"/>`+
  `<g class="anim-pop" ${delay(2.1)}>${iconAt('infinity',282,66,60,'tone-gold')}</g></svg>`;
}
// Slide processo: animated walk through the whole process in three click-advanced stages (valid admission, execution and Commit, invalid version refused).
// staged:true makes the player finish a stage that is still playing before an advance reveals the next one, so stages never overlap.
// Every element's resting style is the final frame, which print/PDF and reduced motion show.
function processFigure(){
  const F='font-family="DeckInter,Arial,sans-serif"', M=`font-family="'DejaVu Sans Mono','Courier New',monospace"`;
  const t=(x,y,s,o={})=>`<text x="${x}" y="${y}"${o.mono?' xml:space="preserve" style="white-space:pre"':''} font-size="${o.size||22}" ${o.mono?M:F} fill="${o.fill||'#102f3b'}"${o.weight?` font-weight="${o.weight}"`:''}${o.anchor?` text-anchor="${o.anchor}"`:''}>${s}</text>`;
  const line=(d,x,y,s,o={})=>`<g class="anim-fade" style="--d:${d}s;--dur:.35s">${t(x,y,s,{mono:true,size:19,fill:o.fill||'#dce9df'})}</g>`;
  const kw=w=>`<tspan fill="#b4e6c8">${w}</tspan>`, cm=w=>`<tspan fill="#8fa9a4">${w}</tspan>`, bad=w=>`<tspan fill="#f2a48c">${w}</tspan>`;
  const packet=(x,y,dx,d,dur,col,mark=col==='#087869'?'proof':'x')=>`<g class="pr-packet" style="--d:${d}s;--dur:${dur}s;--dx:${dx}px"><rect x="${x}" y="${y-19}" width="58" height="38" rx="7" fill="${col}"/>${iconAt('file',x+8,y-15,30,'tone-paper')}${iconAt(mark,x+30,y-12,24,'tone-paper')}</g>`;
  // Captions: blink (shown a→b), hold (stays until the next step is revealed; deck.css hides it) or final.
  const cap=(a,b,s,mode='')=>{const txt=t(706,600,s,{size:27,anchor:'middle',weight:600,fill:mode==='final'?'#087869':'#102f3b'});
    return mode==='final'?`<g class="anim-fade" style="--d:${a}s;--dur:.5s">${txt}</g>`:mode?`<g class="pr-hold ${mode}"><g class="anim-fade" style="--d:${a}s;--dur:.35s">${txt}</g></g>`:`<g class="pr-caption" style="--d:${a}s;--dur:${b-a}s">${txt}</g>`;};
  return `<svg class="process-figure" viewBox="0 0 1412 620" role="img" aria-label="Animação do processo em três etapas: o administrador instala as leis no banco; o cliente escreve programa e prova, e os dois verificadores conferem a prova contra as leis e aceitam; o código é compilado, executa e publica com Commit; uma versão que lê a nota de Bob é recusada pelos verificadores e o estado fica intacto.">`+
  // static frame: lane A, checkers, compile box, database
  `<rect x="0" y="0" width="440" height="250" rx="10" fill="#173a45"/>`+t(20,32,'programa + prova',{size:19,fill:'#b3c8c6',weight:600})+t(420,32,'ilustração',{size:16,fill:'#8fa9a4',anchor:'end'})+
  `<rect x="540" y="0" width="230" height="500" rx="12" fill="#d8edda" stroke="#087869" stroke-width="3"/>`+
  `<g>${iconAt('shield-check',563,18,40,'tone-green')}</g>`+t(613,46,'Verificadores',{size:23,weight:600})+
  `<rect x="562" y="70" width="186" height="44" rx="8" fill="#f4f1e8" stroke="#a3b3a8"/>${t(580,100,'Bend',{size:22})}`+
  `<rect x="562" y="124" width="186" height="44" rx="8" fill="#f4f1e8" stroke="#a3b3a8"/>${t(580,154,'BendTT',{size:22})}`+
  `<rect x="845" y="55" width="210" height="140" rx="12" fill="#f4f1e8" stroke="#a3b3a8" stroke-width="2"/>${iconAt('gear',868,72,40,'tone-green')}${t(918,100,'Compila',{size:23,weight:600})}${t(868,140,'C nativo · GPU',{size:20,fill:'#637574'})}`+
  `<rect x="1130" y="0" width="282" height="500" rx="12" fill="#f4f1e8" stroke="#a3b3a8" stroke-width="2"/>${iconAt('database',1150,16,40,'tone-green')}${t(1200,46,'Banco',{size:23,weight:600})}`+
  [['alice/n1','#087869'],['alice/n2','#087869'],['bob/n1','#dc6e52']].map(([k,c],i)=>`<rect x="1150" y="${70+i*44}" width="242" height="36" rx="6" fill="#fbf9f1" stroke="#d4d8cb"/><circle cx="1170" cy="${88+i*44}" r="7" fill="${c}"/>${t(1186,95+i*44,k,{mono:true,size:19})}`).join('')+
  // stage 0 (on entry): the administrator installs the laws in the bank, then the client writes, sends, and both checkers accept
  `<g class="anim-fade" style="--d:.3s;--dur:.5s"><rect x="850" y="284" width="210" height="68" rx="10" fill="#f7ecd2" stroke="#b9852f" stroke-width="2"/>${iconAt('admin',862,300,36,'tone-gold')}${t(906,314,'Administrador',{size:20,weight:600})}${t(906,338,'define as leis',{size:17,fill:'#637574'})}</g>`+
  `<path class="anim-draw" style="--d:1s" d="M1064 318H1146" stroke="#b9852f" stroke-width="3" fill="none"/>`+packet(1064,318,82,1,1.4,'#b9852f','admin')+
  `<g class="anim-pop" style="--d:2.5s"><rect x="1150" y="288" width="242" height="60" rx="8" fill="#f7ecd2" stroke="#b9852f" stroke-width="2"/>${t(1166,313,'Lei de acesso',{size:18,weight:600,fill:'#7a5a1e'})}${t(1166,337,'cada um lê só as suas notas',{size:16,fill:'#102f3b'})}</g>`+
  `<path class="anim-draw" style="--d:12.9s" d="M1150 304H1140V244H774" stroke="#b9852f" stroke-width="3" fill="none"/><g class="anim-fade" style="--d:12.9s;--dur:.4s"><rect x="1147" y="285" width="248" height="66" rx="10" fill="none" stroke="#b9852f" stroke-width="4"/></g>`+
  cap(.3,3.3,'1 · O administrador instala as leis no banco')+
  line(4,20,66,`${kw('def')} ler_nota(ctx, id):`)+line(4.6,20,92,`  ${kw('if')} mine(ctx, id):`)+line(5.2,20,118,`    ${kw('return')} read("notes", id)`)+
  line(6.4,20,150,cm('# certificado'))+line(7.1,20,176,`${kw('def')} prova(ctx, id, s):`)+line(7.9,20,202,`  ${cm('# só lê no ramo mine(ctx, id)')}`)+line(8.7,20,228,`  ReadScope(ctx.id, id) ${kw('✓')}`)+
  `<path class="anim-draw" style="--d:10.6s" d="M444 125H536" stroke="#087869" stroke-width="3" fill="none"/>`+packet(440,125,96,10.6,1.8,'#087869')+
  `<g class="anim-pop" style="--d:13.2s">${iconAt('check',708,78,30,'tone-green')}</g><g class="anim-pop" style="--d:14.2s">${iconAt('check',708,132,30,'tone-green')}</g>`+
  `<g class="anim-fade" style="--d:14.8s">${t(655,212,'aceito',{size:24,weight:600,fill:'#087869',anchor:'middle'})}</g>`+
  cap(3.3,10.5,'2 · O cliente escreve o programa e a prova de que segue as leis')+cap(10.5,12.9,'3 · Envia os dois ao banco')+cap(12.9,0,'4 · Os verificadores conferem a prova contra as leis','pr-hold-0')+
  // stage 1 (→): compile, execute, Commit
  step(1,`<path class="anim-draw" style="--d:.2s" d="M774 125H841" stroke="#087869" stroke-width="3" fill="none"/>`+packet(772,125,70,.2,1.4,'#087869')+
   `<g class="anim-fade" style="--d:2.6s">${t(868,175,'executável selado',{size:18,fill:'#087869'})}</g>`+
   `<path class="anim-draw" style="--d:3.2s" d="M1059 125H1126" stroke="#087869" stroke-width="3" fill="none"/>`+packet(1058,125,70,3.2,1.4,'#087869')+
   `<g class="anim-fade" style="--d:4.6s"><rect x="1150" y="70" width="242" height="36" rx="6" fill="none" stroke="#087869" stroke-width="3"/></g>`+
   `<g class="anim-pop" style="--d:5.2s"><rect x="1150" y="212" width="242" height="48" rx="24" fill="#087869"/>${t(1271,244,'Commit · publica',{size:21,weight:600,fill:'#f4f1e8',anchor:'middle'})}</g>`+
   cap(.3,3.8,'5 · Compila; só executa após os dois aceitarem')+cap(3.8,0,'6 · Executa e publica o resultado','pr-hold-1'))+
  // stage 2 (→): an invalid version is refused before running
  step(2,`<g class="anim-fade-up"><rect x="0" y="300" width="440" height="200" rx="10" fill="#173a45" stroke="#dc6e52" stroke-width="2"/>${t(20,332,'versão inválida',{size:19,fill:'#f2a48c',weight:600})}</g>`+
   line(.6,20,372,`${kw('def')} ler_nota(ctx, id):`)+line(1.3,20,400,`  ${kw('return')} read("notes", ${bad('"bob/n1"')})`)+
   line(2.1,20,440,`${kw('def')} prova(ctx, id, s):`)+line(2.7,20,468,`  ReadScope(ctx.id, ${bad('"bob/n1"')}) ${bad('?')}`)+
   `<path class="anim-draw" style="--d:3s" d="M444 400H536" stroke="#dc6e52" stroke-width="3" fill="none"/>`+packet(440,400,96,3,1.8,'#dc6e52')+
   `<g class="anim-pop" style="--d:5.2s"><circle cx="655" cy="400" r="34" fill="#dc6e52"/>${iconAt('x',637,382,36,'tone-paper')}</g>`+
   `<g class="anim-fade" style="--d:5.9s">${t(655,462,'recusado',{size:24,weight:600,fill:'#a14732',anchor:'middle'})}${t(655,488,'antes de executar',{size:18,fill:'#a14732',anchor:'middle'})}</g>`+
   `<path class="anim-fade" style="--d:6.8s" d="M774 400H1126" stroke="#a3b3a8" stroke-width="3" stroke-dasharray="8 8" fill="none"/>`+
   `<g class="anim-pop" style="--d:7.2s"><rect x="1150" y="376" width="242" height="48" rx="24" fill="#e2e6dc" stroke="#637574"/>${t(1271,408,'Keep · estado intacto',{size:20,weight:600,anchor:'middle'})}</g>`+
   cap(0,6.8,'7 · Uma versão tenta ler a nota de Bob…')+cap(6.8,10.8,'8 · …e é recusada antes de executar; o estado fica intacto')+
   cap(10.8,0,'Só executa o que tem prova aceita, não importa quem escreveu','final'))+
  `</svg>`;
}
const slides=[
{
 id:'inicio',title:'JayDB2',theme:'dark cover',seconds:20,
 html:`<p class="kicker">Ciência da Computação · PUC Minas</p><h1>JayDB2</h1><p class="cover-subtitle">Um banco de dados<br>que verifica provas<br>antes de executar programas</p><div class="cover-authors">Gabriel Jota Lizardo<br><span class="cover-author-label">Orientador<br>Gabriel Barbosa da Fonseca</span></div>`,
 bottom:'',
 notes:`O JayDB2 é um banco de dados experimental. O cliente envia um programa com uma prova de que ele segue as regras do administrador, e o banco verifica essa prova antes de executar. Vou mostrar o problema, acompanhar um pedido simples e apresentar o que construí, verifiquei e medi.`,
 sources:[sources.artifact]
},
{
 id:'contexto',title:'Segurança de dados virou uma corrida',seconds:50,
 html:`<p class="kicker">Motivação</p><h2>Segurança de dados virou uma corrida</h2><div class="contexto-news"><div class="contexto-slot anim-fade-up" style="--d:.15s;--dur:.8s"><article class="contexto-clip contexto-clip-a"><header class="contexto-masthead"><span>${icon('robot',{size:26})}Inteligência de ameaças</span><span>16 nov 2026</span></header>${contextoRaceVisual()}<h3 class="contexto-headline">Google: atacantes já usam agentes de IA para achar e explorar falhas</h3><p class="contexto-dek">Pela primeira vez, descoberta e exploração foram automatizadas sem um humano no ciclo.</p></article></div><div class="contexto-slot fragment" data-step="1"><div class="anim-fade-up" style="--dur:.8s"><article class="contexto-clip contexto-clip-b"><header class="contexto-masthead"><span>${icon('news',{size:26})}Segurança de dados</span><span>9 jun 2026</span></header>${contextoApiVisual()}<h3 class="contexto-headline">ServiceNow: API aceitava consultas sem login a dados de clientes</h3><p class="contexto-dek">A empresa confirmou consultas a tabelas de clientes; a correção passou a exigir autenticação.</p></article></div></div></div>`,
 bottom:'Fontes: Google Threat Intelligence Group (16/11/2026); BleepingComputer, com o comunicado da ServiceNow (09/06/2026).',
 notes:`Começo com duas notícias deste ano. Em novembro, o grupo de inteligência de ameaças do Google relatou atacantes usando agentes de IA para achar e explorar falhas sem um humano no ciclo. Defensores também usam IA para corrigir falhas. É uma corrida sem fim: cada correção fecha uma falha, sem garantir que não exista outra. [→] Um exemplo do tipo de falha que essa corrida explora: em junho, a ServiceNow confirmou que uma API aceitava consultas sem login a tabelas de clientes; a correção foi exigir autenticação na configuração. A regra existia, mas dependia de código e configuração corretos. Este trabalho propõe sair dessa corrida: em vez de procurar falhas, o banco exige a prova de que o programa respeita as regras e a confere antes de executar. Assim, a garantia não depende do esforço do atacante, humano ou de IA.`,
 sources:[sources.servicenow,sources.gtig]
},
{
 id:'o-que-e',title:'O que é o JayDB2',seconds:40,
 html:`<p class="kicker">A proposta</p><h2>O que é o JayDB2</h2><div class="oquee-layout"><ul class="oquee-list">${oqueeRow(1,'database','Banco de dados','Guarda as tabelas e o estado publicado.',.1)}${oqueeRow(2,'admin','Leis do administrador','Esquema e regras da aplicação.',.35)}${oqueeRow(3,'code','Cliente','Envia um programa e seu certificado.',.6)}${oqueeRow(4,'shield-check','Verificação','Só executa com prova aceita.',.85)}</ul><figure class="oquee-figure anim-fade" style="--dur:.8s"><div class="oquee-image"><img src="assets/jaydb2-system.webp" alt="Ilustração conceitual: blocos de banco de dados com um portal de vidro verde na entrada, uma folha dourada de regras sobre o portal e folhas de papel diante dele.">${oqueePin(1,70,24,.3)}${oqueePin(2,33,38,.55)}${oqueePin(3,15,70,.8)}${oqueePin(4,44,63,1.05)}</div></figure></div><div class="oquee-band anim-fade-up" ${delay(1.2)}><span class="oquee-band-label">${icon('refresh',{size:32,cls:'tone-green'})}Fim da transação:</span><span class="oquee-chip oquee-commit">${icon('send',{size:30})}<span><strong>Commit</strong> publica o resultado completo</span></span><span class="oquee-chip oquee-keep">${icon('database',{size:30})}<span><strong>Keep</strong> preserva o estado anterior</span></span></div>`,
 bottom:'Ideia de origem: proof-carrying code (Necula, 1997).',
 notes:`O que é o JayDB2? Primeiro, um banco de dados: guarda as tabelas e o estado publicado. Segundo, o administrador instala o esquema e as leis que todo programa precisa respeitar; na ilustração, a folha dourada. Terceiro, o cliente não envia SQL: envia um programa e um certificado, a prova de que ele respeita as leis. Quarto, o banco verifica o certificado na entrada e só executa com prova aceita, como uma transação: Commit publica o resultado completo; Keep preserva o estado anterior. A ideia vem do proof-carrying code, de Necula, em 1997: quem produz o código envia a prova, e quem executa só a confere.`,
 sources:[sources.artifact,sources.laws,sources.necula]
},
{
 id:'processo',title:'O processo completo',seconds:55,staged:true,
 html:`<p class="kicker">Visão geral</p><h2>O processo completo</h2>${processFigure()}`,
 bottom:'Animação ilustrativa; o código é simplificado. Os passos seguem o serviço real.',
 notes:`Antes dos detalhes, o processo inteiro, numa animação com código simplificado. Primeiro, o administrador instala no banco as leis da aplicação; aqui, cada usuário só lê as próprias notas. Só depois os clientes enviam programas. O cliente escreve o programa e, junto, o certificado: a prova de que ele só lê a nota no ramo em que a chave é de quem chama. Envia os dois ao banco, onde dois verificadores, Bend e BendTT, conferem a prova contra essas leis. [→] O código é compilado e só executa depois que os dois aceitam; então publica o resultado com Commit. [→] Agora uma versão que tenta ler a nota de Bob: a prova não fecha, os verificadores recusam, e o programa nem começa; o estado fica intacto. O banco só executa o que tem prova aceita, não importa quem escreveu: uma pessoa, um modelo de linguagem, o chamado LLM, ou um atacante.`,
 sources:[sources.laws,sources.artifact]
},
{
 id:'pedido',title:'Um pedido de Alice',seconds:35,
 html:`<p class="kicker">Exemplo: notas compartilhadas</p><h2>Um pedido de Alice</h2><div class="pedido-layout"><section><div class="pedido-request anim-fade-up">${badge('user',{size:72,tone:'green'})}<p class="request">Salve uma nota para mim e inclua essa nota na minha lista.</p></div><div class="fragment" data-step="1"><div class="pedido-group pedido-must anim-fade-up"><h3>${badge('check',{size:56,tone:'green'})}O programa deve</h3><ul><li>${icon('file',{size:34,cls:'tone-green'})}<span>criar a nota <code>alice/n1</code></span></li><li>${icon('table',{size:34,cls:'tone-green'})}<span>incluir <code>n1</code> no diretório de Alice</span></li></ul></div></div><div class="fragment" data-step="2"><div class="pedido-group pedido-mustnot anim-fade-up"><h3>${badge('x',{size:56,tone:'coral'})}E não pode</h3><ul><li>${icon('lock',{size:34,cls:'tone-coral'})}<span>ler ou alterar notas de Bob, como <code>bob/n7</code></span></li></ul></div></div></section><figure class="pedido-figure"><div class="pedido-image"><img src="assets/notes-collections.webp" alt="Ilustração conceitual: notas de dois donos no mesmo recipiente, cada grupo com sua própria ficha de índice."><span class="pedido-tag pedido-tag-alice anim-pop" ${delay(.3)}><i></i>Alice</span><span class="pedido-tag pedido-tag-bob anim-pop" ${delay(.45)}><i></i>Bob</span><span class="fragment pedido-tag-step" data-step="1"><span class="pedido-tag pedido-tag-new anim-pop">${icon('sparkle',{size:26})}Nota + entrada no diretório</span></span></div><figcaption>Uma tabela de notas · um diretório por usuário</figcaption></figure></div>`,
 bottom:'Identificadores n1 e n7 ilustrativos. A interface recebe programa e certificado em Bend.',
 notes:`Na animação, o programa só lia uma nota. Agora acompanho um pedido com duas escritas. Alice pede: salve uma nota para mim e inclua essa nota na minha lista. Há uma tabela de notas compartilhada por todos e um diretório por usuário, a lista das suas notas. Programa e certificado são escritos em Bend, a linguagem que apresento adiante. [→] O programa cria a nota alice/n1 e inclui n1 no diretório de Alice. [→] E o programa não pode ler nem alterar notas de Bob, como bob/n7, mesmo na mesma tabela. Os identificadores são ilustrativos.`,
 sources:[sources.rls]
},
{
 id:'leis',title:'As regras da aplicação de notas',seconds:40,
 html:`<p class="kicker">Leis instaladas pelo administrador</p><h2>As regras da aplicação de notas</h2><div class="leis-cards"><div class="anim-fade-up" ${delay(.1)}>${leisCard('key','Propriedade','Cada usuário lê e escreve apenas chaves do próprio espaço.','Alice escreve <code>alice/n1</code>','Alice lê <code>bob/n7</code>','Exigida em cada acesso','refresh','leis-when-access')}</div><div class="fragment" data-step="1"><div class="anim-fade-up">${leisCard('user','Dono da nota','A nota gravada tem como dono o usuário autenticado; o dono não muda.','<code>alice/n1</code> com dono alice','<code>alice/n1</code> com dono bob','Exigida em cada acesso','refresh','leis-when-access')}</div></div><div class="fragment" data-step="2"><div class="anim-fade-up">${leisCard('table','Diretório exato','O diretório lista todas as notas do dono e nenhuma de outra pessoa.','nota e entrada juntas','nota publicada sem entrada','Exigida na publicação','send','leis-when-publish')}</div></div></div>`,
 bottom:'A aplicação também define um administrador com leitura ampliada e sem exceção de escrita.',
 notes:`São três obrigações. Primeira, propriedade: cada usuário lê e escreve apenas chaves do próprio espaço; Alice pode escrever alice/n1, mas não ler bob/n7. O administrador tem leitura ampliada, sem exceção de escrita. Vale em cada acesso, inclusive no meio do programa. [→] Segunda, dono da nota: o dono gravado é o usuário autenticado, e uma atualização não o troca; também vale em cada acesso. [→] Terceira, diretório exato: o diretório lista todas as notas do dono e nenhuma alheia. Essa vale só no estado publicado. As três estão escritas em Bend e definem o que o certificado precisa provar.`,
 sources:[sources.rls,source('Leis da aplicação de notas','applications/rls/Policy.bend')]
},
{
 id:'transacao',title:'Como uma transação publica o resultado',seconds:35,
 html:`<p class="kicker">Proposta privada e publicação</p><h2>Como uma transação publica o resultado</h2>${transactionFigure()}<p class="small diagram-note">${icon('refresh',{size:30,cls:'tone-green'})} Cada acesso precisa ser permitido. ${icon('send',{size:30,cls:'tone-green'})} A consistência do diretório vale na publicação.</p>`,
 bottom:'',
 notes:`Antes do pedido, não há nota e o diretório de Alice está vazio. [→] O programa trabalha numa proposta privada, invisível aos demais, e primeiro cria a nota. O diretório fica desatualizado, o que é permitido, porque a lei do diretório não vale nos passos intermediários. Já a lei de acesso vale sempre: a proposta privada não permite ler Bob. [→] Depois, o programa inclui n1 no diretório. [→] Só então o Commit publica o par; até lá, os outros clientes veem o estado anterior. Se o programa recusa o pedido, a proposta é descartada.`,
 sources:[sources.rls,sources.laws]
},
{
 id:'rejeicoes',title:'Dois erros, duas obrigações',seconds:35,
 html:`<p class="kicker">Controles negativos recusados</p><h2>Dois erros, duas obrigações</h2><div class="rejection-layout rejeicoes-layout"><section>${rejectionFigure()}</section><figure class="terminal-figure fragment" data-step="2"><div class="anim-fade-up"><p class="rejeicoes-terminal-head">${icon('terminal',{size:32,cls:'tone-green'})}Saída real do verificador para <strong>Ler Bob</strong></p><img src="assets/checker-rejection.svg" alt="Saída real de Bend: SOME PROOFS FAIL, expected bob, observed alice, Location false."></div></figure></div>`,
 bottom:`Aplicação de notas: ${pt(value('RlsNegativeFixtures'),0)} negativos causais e ${pt(value('RlsNativeResponses'),0)} respostas nativas conferidas.`,
 notes:`Controles negativos são programas feitos para quebrar essas leis. O primeiro tenta ler uma nota de Bob: esbarra na propriedade, verificada em cada acesso, e a prova de permissão não pode ser construída. [→] O segundo cria a nota sem incluí-la no diretório: cada acesso é permitido, mas falha o diretório exato na publicação. São obrigações independentes; nos dois casos, a admissão é rejeitada e o estado, preservado. [→] À direita, a saída real do verificador no primeiro caso, com a chave concreta bob/00000001: esperava bob e encontrou alice. O log completo está no repositório.`,
 sources:[sources.rls,source('Diagnóstico real: read-bob','paper/presentation/assets/read-bob-check-only.txt'),source('Captura do diagnóstico','paper/presentation/capture_checker_figures.py')]
},
{
 id:'prova',title:'O que a prova acrescenta',seconds:45,
 html:`<p class="kicker">Garantia sobre o programa</p><h2>O que a prova acrescenta</h2><div class="prova-vs"><section class="prova-side anim-fade-up" ${delay(.1)}><img src="assets/test-one-path.webp" alt="Ilustração conceitual: árvore de caminhos de papel em que apenas um caminho está iluminado."><h3>${icon('flask',{size:38,cls:'tone-gold'})}Um teste</h3><p>Executa um caso escolhido<br>e confere seu resultado.</p><p class="small muted">Exemplo: Alice cria n1 a partir<br>de um estado inicial específico.</p></section><div class="prova-mid fragment" data-step="1"><span class="prova-line anim-grow-y"></span><span class="prova-mark anim-pop" ${delay(.15)}>vs</span><span class="prova-line anim-grow-y"></span></div><section class="prova-side fragment" data-step="1"><div class="anim-fade-up" ${delay(.25)}><img src="assets/certificate-all-paths.webp" alt="Ilustração conceitual: a mesma árvore de caminhos, toda sob vidro, com um selo."><h3>${icon('proof',{size:38,cls:'tone-green'})}Um certificado</h3><p>Cobre todos os estados válidos<br>e todos os caminhos do programa.</p><p class="small muted">Inclui resultados ausentes,<br>recusas e passos intermediários.</p></div></section></div>`,
 bottom:'A terminação é uma obrigação adicional. A garantia vale sob as premissas declaradas (T1–T3).',
 notes:`Acabamos de ver um pedido aceito e duas rejeições. O que esses casos estabelecem? Testes e provas respondem a perguntas diferentes. Um teste executa um caso concreto, como Alice criando n1 a partir de um estado específico, e confere a resposta: um caminho iluminado na árvore. [→] O certificado cobre todos os estados iniciais válidos e todos os caminhos reais: a árvore inteira. Se uma leitura pode achar uma linha ou nenhuma, a prova cobre os dois casos, assim como recusas e passos intermediários. A terminação é uma obrigação à parte, sem prazo físico garantido, e tudo vale sob três premissas, T1 a T3, sobre verificadores, compilador e host, que detalho na arquitetura.`,
 sources:[sources.laws,sources.proofs]
},
{
 id:'bend',title:'O que é Bend 2',seconds:70,
 html:`<p class="kicker">A linguagem</p><h2>O que é Bend 2</h2><div class="bend-origin anim-fade" ${delay(.1)}>${bendFlag()}<div><strong>Criada pelo brasileiro Victor Taelin</strong><span>Higher Order Company</span></div></div>${bendTimeline()}<div class="bend-main"><figure class="bend-code fragment" data-step="1"><div class="anim-fade-up"><pre aria-label="Trecho da lei de acesso da aplicação de notas em Bend">${bendCode()}</pre></div></figure><div class="bend-rows"><div class="fragment" data-step="1"><ul class="anim-fade-up" ${delay(.15)}>${bendRow('proof','Tipos dependentes','A lei é um tipo; a prova é uma função desse tipo.')}${bendRow('hourglass','Toda função termina','A recursão só desce em partes menores da entrada.')}</ul></div><div class="fragment" data-step="2"><ul class="anim-fade-up">${bendRow('shield-check','Dois verificadores','Bend e o núcleo BendTT, provado consistente em Lean.')}${bendRow('gpu','C nativo e GPU','Compila para C; <code>f!(x)</code> executa a chamada na GPU.')}</ul></div></div></div><p class="bend-band fragment" data-step="3"><span class="anim-fade-up">${icon('check',{size:34,cls:'tone-green'})}No JayDB2, a prova é checada sobre as mesmas funções que são compiladas e executadas.</span></p>`,
 bottom:'Fontes: repositório e guia do Bend 2.0.39 (github.com/bendlang/bend). Código: trecho simplificado da lei de acesso da aplicação de notas.',
 notes:`Como escrever regras que uma máquina confere? Leis, programas, provas e o núcleo verificado do JayDB2 são escritos em Bend 2, criada pelo pesquisador brasileiro Victor Taelin, da Higher Order Company. O Bend 1, de 2024, era conhecido pelo paralelismo automático em CPU e GPU; o Bend 2, lançado em setembro de 2026, é uma linguagem nova, com provas. Uso a versão 2.0.39. [→] Bend tem tipos dependentes: a lei é um tipo, e a prova é uma função desse tipo. No exemplo, a lei de acesso das notas: um usuário comum só lê chaves que começam com o próprio nome, e o administrador lê todas; o certificado prova que toda leitura do programa a cumpre. Toda função precisa terminar; senão, uma função infinita provaria qualquer coisa. [→] Dois verificadores conferem as provas: o do Bend e o núcleo BendTT, provado consistente em Lean, outro sistema de provas; ou seja, não prova contradições. O mesmo código compila para C nativo, e uma chamada marcada com exclamação pode rodar na GPU. [→] Assim, a prova vale para as funções que de fato executam. Compilador e runtime, de uma linguagem nova, não são provados: ficam na base de confiança.`,
 sources:[{label:'Bend 2 (repositório e guia)',url:'https://github.com/bendlang/bend'},sources.proofs]
},
{
 id:'admissao',title:'Como um programa é admitido',seconds:40,
 html:`<p class="kicker">Admissão</p><h2>Como um programa é admitido</h2><p class="small diagram-intro">O cliente demonstra que seu programa respeita as leis instaladas pelo administrador.</p>${admissionFigure()}`,
 bottom:'',
 notes:`Da linguagem, volto ao banco. O caminho de admissão, que já vimos aceitar e recusar, tem um contrato preciso. O cliente envia programa, prova, argumentos e a credencial, que identifica quem chama. O verificador confere se a prova demonstra as leis instaladas para o programa exato que vai executar. A prova é um objeto formal checado por máquina, não uma explicação em linguagem natural nem a palavra de quem gerou o programa. [→] Se aceita, o programa roda numa proposta privada, a partir do estado atual. [→] Se rejeita, nem começa, e o estado fica como estava. Resta uma pergunta: como garantir que o executável lançado vem exatamente do programa que os verificadores conferiram?`,
 sources:[sources.laws,sources.artifact]
},
{
 id:'arquitetura',title:'Da prova ao código executado',seconds:70,
 html:`<p class="kicker">Arquitetura</p><h2>Da prova ao código executado</h2>${arquiteturaFigure()}`,
 bottom:'Bend 2.0.39 / BendTT · Rust 1.98.0 · Node 24.19.0 · Clang 19.1.1',
 notes:`A resposta está na implementação, em duas faixas: a admissão, antes de qualquer execução, e cada chamada. Na admissão, o Node monta o Book, as definições Bend do programa e da prova. Bend e BendTT conferem esse mesmo Book, e os dois precisam aceitar; confiar neles é a premissa T1. [→] O mesmo Book é compilado para C e para um executável nativo; confiar nessa compilação é a premissa T2. O ponto central é o vínculo: selos conferem o Book antes e depois de emitir o C, e hashes ligam o executável às fontes verificadas. Nada é liberado antes disso; esse vínculo também está em T1. [→] A cada chamada roda um processo, o worker, com funções provadas em Bend: o Gate autentica e inicia exatamente o programa admitido, o interpretador executa cada ação e o finalizador decide entre Commit e Keep. A execução nativa dessas funções depende de T2. [→] O host, em Rust, só cumpre a decisão: publica ou preserva o estado. Confiar nessa parte física é a premissa T3. A próxima chamada parte do estado publicado.`,
 sources:[sources.proofs,sources.evidence,sources.gpu]
},
{
 id:'garantias',title:'O alcance das garantias',theme:'dark',seconds:35,
 html:`<p class="kicker">Base de confiança explícita</p><h2>O alcance das garantias</h2>${trustFigure()}`,
 bottom:'Premissas: configuração e estado inicial válidos. Não provados: durabilidade após falhas, recuperação geral e isolamento concorrente.',
 notes:`Resumindo o alcance das garantias. No centro, o núcleo provado em Bend: admissão do programa exato, leis em cada passo real, finalização com estado e resposta corretos e execução lógica finita. Em volta, a base de confiança explícita: T1, verificadores, vínculo exato e auditoria das fontes; T2, compilador e runtime; T3, o trabalho físico do host, como fornecer o estado atual e publicar a decisão. Configuração e estado inicial válidos são premissas. Durabilidade após falhas, recuperação geral e isolamento concorrente ficam fora desses teoremas.`,
 sources:[sources.proofs]
},
{
 id:'llms',title:'Onde os LLMs entram',seconds:60,
 html:`<p class="kicker">Autoria assistida por IA</p><h2>Onde os LLMs entram</h2><div class="llm-layout"><section>${llmFigure()}<ul class="llms-points"><li class="anim-fade-up" ${delay(.2)}>${icon('warning',{size:40,cls:'tone-coral'})}<span>Código gerado pode parecer correto e estar errado.</span></li><li class="fragment" data-step="1">${icon('shield-check',{size:40,cls:'tone-green'})}<span>Confia-se nas leis e no verificador, não no modelo.</span></li><li class="fragment" data-step="2">${icon('refresh',{size:40,cls:'tone-coral'})}<span>Prova rejeitada: o gerador corrige e tenta de novo.</span></li></ul></section><figure class="illustration"><img src="assets/program-proof-generator.webp" alt="Ilustração conceitual: gerador produz programa e certificado em folhas separadas diante de um portal de verificação independente."/></figure></div>`,
 bottom:`Geração de provas por LLMs: Baldur (Isabelle/HOL), Misu et al. (Dafny), AutoVerus (Verus). O JayDB2 trata do lado que recebe as provas.`,
 notes:`Como a garantia depende das leis e do verificador, em T1, e não de quem escreveu o programa, ela vale também para código gerado por IA. LLMs e agentes já escrevem código que lê e altera dados; esse código pode parecer correto e estar errado, e revisar cada programa à mão não acompanha o volume. No JayDB2, o usuário expressa uma intenção, e o LLM, com bibliotecas de provas, produz programa e prova. [→] O verificador confere a prova contra as leis instaladas: sim ou não, sem depender da explicação do modelo. Confia-se nas leis e no verificador, não no gerador. [→] Se a prova falha, o gerador recebe a rejeição, corrige e tenta de novo; nada executa enquanto isso. Baldur, o trabalho de Misu e colegas e o AutoVerus estudam como gerar provas; o JayDB2 trata de recebê-las. O uso de IA neste trabalho está declarado no artigo e no apêndice.`,
 sources:[sources.ai,sources.baldur,sources.misu,sources.autoverus]
},
{
 id:'aplicacoes',title:'A mesma interface em quatro aplicações',seconds:55,
 html:`<p class="kicker">Aplicações certificadas</p><h2>A mesma interface em quatro aplicações</h2><div class="aplic-grid">${[
  ['Disponibilidade','table','Item livre ou ocupado, com índice por usuário','Só as próprias tabelas e índices','Índice corresponde à linha principal','ler o índice de Bob; omitir o índice'],
  ['Vouchers','refresh','Emite vouchers; repetição idêntica não reemite','Permissão atual e protocolo de recibos','Voucher e recibo consistentes','quebrar o par voucher–recibo'],
  ['Notas','news','Tabela compartilhada e um diretório por usuário','Namespace próprio; dono preservado','Diretório lista exatamente as notas','ler nota alheia; forjar dono; omitir entrada'],
  ['Simulação','chart-line','Cálculo em CPU ou CUDA; terminação provada','Só o próprio cenário e o próprio resultado','Finalizador verificado; sem lei extra','ler cenário ou gravar resultado alheio']
 ].map(aplicacaoCard).join('')}</div>`,
 bottom:'Programa, certificado, credencial e argumentos em todas. Cada variante inválida é rejeitada antes da execução.',
 notes:`Passo à avaliação: primeiro, se as provas impõem acesso e consistência em aplicações reais. As quatro aplicações, incluindo a de notas, usam a mesma interface: programa, certificado, credencial e argumentos. Cada cartão mostra a regra de cada acesso, a regra da publicação e uma variante rejeitada. Em Disponibilidade, cada usuário tem suas próprias tabelas de itens e de índice; só toca as suas, e ao publicar o índice precisa corresponder à linha principal. Em Vouchers, o identificador do pedido fica ligado à entrada e ao resultado guardado, então uma repetição idêntica, com a permissão ainda válida, devolve o resultado sem nova emissão. A Simulação, que detalho adiante, é o cálculo pesado: lê só o próprio cenário, grava só o próprio resultado e tem terminação provada; sem lei extra de publicação, o finalizador verificado confere estrutura e limites, e o valor numérico é testado, não provado.`,
 sources:[sources.rls,sources.voucher,source('Disponibilidade e índices','applications/indexed/README.md'),sources.simulation]
},
{
 id:'evidencia',title:'Como a correção foi conferida',seconds:45,
 html:`<p class="kicker">Evidências de correção</p><h2>Como a correção foi conferida</h2><div class="evid-grid">${
  evidenciaCard(0,{iconName:'proof',tone:'green',title:'Teoremas',question:'O que vale para todos os casos',text:'Provas sobre as funções executáveis: Gate, interpretador e finalizador.',
   body:`<ul class="evid-checks">${['Admissão exata','Leis em cada passo','Finalização correta','Execução finita'].map(evidenciaCheck).join('')}</ul>`,checker:'Bend e BendTT',checkerIcon:'shield-check'})+
  evidenciaCard(1,{iconName:'x',tone:'coral',title:'Controles negativos',question:'O que precisa ser recusado',text:'Variantes inválidas devem falhar na obrigação esperada, nos dois verificadores.',
   body:`<div class="evid-stats">${evidenciaStat(value('NegativeFixtures'),'variantes<br>do núcleo')}${evidenciaStat(value('RlsNegativeFixtures'),'variantes<br>de notas')}</div>`,checker:'Bend e BendTT',checkerIcon:'shield-check'})+
  evidenciaCard(2,{iconName:'play',tone:'ink',title:'Sessões nativas',question:'O que o serviço real faz',text:'O serviço real recebe pedidos; respostas e estados completos são conferidos.',
   body:`<div class="evid-stats">${evidenciaStat(value('RlsNativeResponses'),'respostas na<br>sessão de notas')}</div><ul class="evid-checks">${evidenciaCheck('Estado inalterado após cada rejeição')}</ul>`,checker:'Serviço nativo em Rust',checkerIcon:'server'})
 }</div>`,
 bottom:'Contadores de evidências diferentes, não um total de testes. Execuções retidas com sucesso: make verify-contract, make verify e make test.',
 notes:`Conferi a correção de três formas. Primeiro, teoremas sobre as próprias funções executáveis, o Gate, o interpretador e o finalizador, e não sobre um modelo separado: admissão exata, leis em cada passo, finalização correta e execução finita, sob T1 a T3. [→] Segundo, controles negativos: um teorema pode ser verdadeiro e fraco demais, então construí entradas inválidas. As ${pt(value('NegativeFixtures'),0)} provas falsas do núcleo e as ${pt(value('RlsNegativeFixtures'),0)} variantes da aplicação de notas falharam na obrigação esperada, nos dois verificadores. [→] Terceiro, sessões nativas: enviei pedidos ao serviço real e conferi cada resposta e o estado completo; nas notas, ${pt(value('RlsNativeResponses'),0)} respostas, com o estado inalterado após cada rejeição. São contadores diferentes, não um total de testes.`,
 sources:[sources.evidence,sources.proofs,sources.rls]
},
{
 id:'reuso',title:'A prova pode ser reutilizada',seconds:40,
 html:`<p class="kicker">E1–E2 · leitura · preparar uma vez, chamar muitas vezes</p><h2>A prova pode ser reutilizada</h2><div class="reuso-flow">${reuseFlow()}</div><div class="chart-area reuso-chart">${reuseChart()}</div>`,
 bottom:`E1: n=${pt(value('OrdinarySamples'),0)}. E2 volátil: n=${pt(value('PreparedSamples'),0)} chamadas e ${pt(value('RegistrationSamples'),0)} preparações. Medianas; perfis de compilação diferentes; escala logarítmica.`,
 notes:`Agora o custo. Uma chamada ordinária refaz a admissão, verificar e compilar: uma leitura simples custa ${pt(value('OrdinaryReadMedianSeconds'))} segundos. Com um certificado universal, válido para qualquer credencial e argumentos, o banco prepara o programa uma vez, em ${pt(value('RegistrationReadVolatileMedianSeconds'))} segundos. Depois, cada chamada reutiliza o programa admitido sem nova checagem nem compilação, mas ainda autentica o cliente. A leitura preparada volátil, em memória, custa ${pt(value('PreparedReadVolatileMedianMs'))} milissegundos: de segundos para milissegundos, em eixo logarítmico. Pelas medianas, preparar compensa a partir de ${pt(value('BreakEvenReadCalls'),0)} chamadas. A preparação compila com mais otimização; como os perfis diferem, comparo caminhos completos, sem isolar o custo da checagem.`,
 sources:[sources.evidence,sources.prepared]
},
{
 id:'sql',title:'SQL ainda vence nas operações pontuais',seconds:55,
 html:`<p class="kicker">E3 · ${pt(value('ScalingSmallRows'),0)} linhas · gravação durável</p><h2>SQL ainda vence nas operações pontuais</h2><div class="chart-area sql-chart">${sqlChart()}</div><div class="sql-takeaways"><section class="anim-fade-up" ${delay(2.1)}>${badge('check',{size:56,tone:'green'})}<p><strong>Chamada preparada: sem checagem</strong>O programa já foi admitido na preparação.</p></section><section class="anim-fade-up" ${delay(2.4)}>${badge('layers',{size:56,tone:'coral'})}<p><strong>O que ainda custa</strong>Worker, conferências de integridade e o estado completo.</p></section></div>`,
 bottom:`Medianas em ms. n=${pt(value('ComparisonSamples'),0)} por operação/sistema/condição. JayDB2 preparado durável. SQLite sem regra de dono. Razão em relação ao PostgreSQL.`,
 notes:`Agora o JayDB2 preparado contra PostgreSQL e SQLite, todos duráveis, numa tabela de ${pt(value('ScalingSmallRows'),0)} linhas, em eixos logarítmicos. Na leitura, o PostgreSQL leva ${pt(value('PostgresPointReadMedianMs'),3)} milissegundos e o JayDB2 ${pt(value('JayPointReadMedianMs'),3)}: cerca de ${pt(value('JayPointReadOverPostgres'),0)} vezes mais. Na atualização durável, a diferença cai para cerca de ${pt(value('JayPointUpdateOverPostgres'),0)} vezes, porque a sincronização com o disco pesa para todos. A chamada preparada não checa a prova; o custo restante vem de iniciar um worker a cada chamada, das conferências de integridade e do estado completo. O SQLite não impõe regra de dono, e drivers e formatos de resposta diferem. A conclusão: o protótipo custa mais que bancos convencionais, sem atribuir todo esse custo às provas.`,
 sources:[sources.evidence]
},
{
 id:'escala',title:'Cada operação percorre todo o estado',seconds:50,
 html:`<p class="kicker">E5 · latência conforme o número de linhas</p><h2>Cada operação percorre todo o estado</h2><div class="escala-layout">${scalePictogram()}<div class="chart-area escala-chart">${scaleChart()}</div></div>`,
 bottom:`${pt(value('ScalingSessionCount'),0)} sessão, ${pt(value('ScalingSamples'),0)} amostras por ponto/operação/modo. Medianas e intervalo interquartil. Linhas conectam medidas.`,
 notes:`Aqui aumento o número de linhas. No protótipo, cada chamada transfere, decodifica e valida o estado inteiro, mesmo para ler uma chave. Por isso a latência cresce quase em linha reta: a leitura volátil vai de ${pt(value('ScalingSmallVolatileReadMedianMs'))} para ${pt(value('ScalingMaximumVolatileReadMedianMs'))} milissegundos, e a atualização durável de ${pt(value('ScalingSmallPersistentUpdateMedianMs'))} para ${pt(value('ScalingMaximumPersistentUpdateMedianMs'))}. Ler a primeira chave custa o mesmo que ler a última, ${pt(value('ScalingFirstKeyLargeMs'),1)} contra ${pt(value('ScalingMaximumVolatileReadMedianMs'),1)} milissegundos. Isso é consistente com o estado completo dominando, mas não isola cada mecanismo. À direita, o teto configurado: ${pt(value('StateLimitBytes'),0)} bytes, que comportam ${pt(value('StateMaximumRows'),0)} linhas deste tamanho; a linha seguinte é recusada e o estado anterior, preservado.`,
 sources:[sources.evidence]
},
{
 id:'gpu',title:'Suporte a GPU',seconds:65,
 html:`<p class="kicker">Backends de execução</p><h2>Suporte a GPU</h2><p class="small diagram-intro gpu-intro">${icon('flask',{size:38,cls:'tone-green'})}<span>A simulação usa caminhadas aleatórias inteiras. O programa marca o trecho paralelo com <code>!</code>.</span></p>${gpuFigure()}<div class="gpu-notes"><p>${icon('cpu',{size:36,cls:'tone-green'})}<span>Autenticação e controle seguem na CPU.</span></p><p>${icon('x',{size:36,cls:'tone-coral'})}<span>Uma falha na GPU descarta a proposta.</span></p></div>`,
 bottom:'Resultados numéricos conferidos com oráculos Python/NumPy: evidência de teste, não prova.',
 notes:`A quarta aplicação simula muitas caminhadas aleatórias com inteiros. O programa marca o trecho paralelo com um ponto de exclamação e, se o administrador ativar a GPU, o Bend executa esse trecho em CUDA. A admissão é a mesma: os dois verificadores aceitam o programa antes de qualquer código GPU. [→] O preço é uma base de confiança maior: runtime CUDA, o compilador NVRTC, driver, memória gerenciada e GPU entram em T2. [→] As obrigações, o Gate e o finalizador verificados são os mesmos; variantes que leem ou gravam no cenário de outro usuário falham nos dois verificadores, e com CUDA ativo a gravação indevida é recusada antes de gerar código C ou GPU. Autenticação e controle seguem na CPU, e uma falha na GPU descarta a proposta, sem recorrer à CPU em silêncio. A correção numérica é testada, não provada.`,
 sources:[sources.gpu,sources.simulation,source('Evidência GPU','paper/evidence/gpu-programs.md')]
},
{
 id:'simulacao',title:'Quando a GPU compensa',seconds:65,
 html:`<p class="kicker">E6 · simulação certificada · chamadas completas</p><h2>Quando a GPU compensa</h2><div class="chart-area" style="height:430px;margin-top:22px">${simulationChart()}</div><div class="takeaways"><section class="anim-fade-up" style="--d:2.1s"><strong>CUDA: ~${pt(value('SimulationSmallCudaMs'),0)} ms já na menor</strong>A inicialização do processo e da GPU domina as chamadas pequenas.</section><section class="anim-fade-up" style="--d:2.35s"><strong>CUDA vence só na maior carga</strong>CUDA ${pt(value('SimulationLargeCudaMs'),0)} ms<br>contra CPU-16 ${pt(value('SimulationLargeCpuSixteenMs'),0)} ms.</section><section class="anim-fade-up" style="--d:2.6s"><strong>Supera SQL nas cargas grandes</strong>CPU-16 ${pt(value('SimulationMidCpuSixteenMs'),0)} ms contra PostgreSQL ${pt(value('SimulationMidPostgresMs'),0)} ms; na maior, SQL esgota ${pt(value('SimulationTimeoutSeconds'),0)} s.</section></div>`,
 bottom:`As obrigações de prova são as mesmas em CUDA. SQL: PL/pgSQL e CTE recursiva executados dentro do banco. Detalhes no apêndice.`,
 notes:`No E6, o experimento da simulação, cada ponto é uma chamada completa, em escala logarítmica, com as mesmas obrigações de prova em CUDA. Primeiro: CUDA custa cerca de ${pt(value('SimulationSmallCudaMs'),0)} milissegundos já na menor carga, porque cada pedido inicia um processo e a GPU. Segundo: só na maior carga a GPU vence a CPU com dezesseis workers do runtime Bend, a CPU-16: ${pt(value('SimulationLargeCudaMs'))} contra ${pt(value('SimulationLargeCpuSixteenMs'))} milissegundos. Terceiro: os bancos SQL só vencem na menor carga. Com ${pt(value('SimulationMidPaths'),0)} caminhos, a CPU-16 leva ${pt(value('SimulationMidCpuSixteenMs'),0)} milissegundos e o PostgreSQL ${pt(value('SimulationMidPostgresMs'),0)}; o SQLite esgota o limite de ${pt(value('SimulationTimeoutSeconds'),0)} segundos, e na maior carga o PostgreSQL também. Para computação pesada dentro do banco, o JayDB2 certificado é muito mais rápido. Há uma sessão, ${pt(value('SimulationRepeats'),0)} amostras por ponto e GPU sem clock fixo; só diferenças grandes têm significado.`,
 sources:[sources.simulation,sources.compute,sources.gpu]
},
{
 id:'limites',title:'Limitações e próximos passos',seconds:50,
 html:`<p class="kicker">Discussão</p><h2>Limitações e próximos passos</h2>${limitsPairs()}`,
 bottom:'Próximos passos são propostas; ainda sem resultados neste trabalho.',
 notes:`Cada limitação aponta um próximo passo. Primeiro: processar o estado completo limita a escala, e o teto compartilhado deixa um usuário esgotar a capacidade dos demais. O passo seguinte: outras representações, capacidade por usuário e workers GPU persistentes. [→] Segundo: as garantias dependem de T1 a T3, com CUDA quando ativado, e não há prova geral de recuperação após falhas; os testes de reabertura do banco são evidência de cenário. O passo seguinte é estender as garantias formais ao host e à recuperação. [→] Terceiro: as políticas ficaram fixas; mudar uma exigiria recertificar os programas preparados afetados, o que não avaliei. [→] Quarto: uma máquina, execução em série, sem isolamento concorrente, e pedidos já conhecidos. O passo seguinte é medir a geração por LLM em pedidos inéditos: aceitação, correções e esforço humano.`,
 sources:[sources.proofs,sources.evidence,sources.rls]
},
{
 id:'conclusao',title:'JayDB2: síntese do trabalho',theme:'dark conclusion',seconds:35,
 html:`${logo('dark','anim-fade')}<p class="kicker">Conclusão</p><h2>Síntese do trabalho</h2>${closingStatements()}<p class="conclusao-thanks anim-fade" ${delay(2.2)}>Obrigado.</p>`,
 bottom:'Gabriel Jota Lizardo · PUC Minas',
 notes:`Para fechar. A pergunta foi se um programa pode chegar ao banco com a prova das regras que precisa respeitar, e se o banco pode verificá-la antes de executá-lo. A resposta construída é um serviço em que a prova fica ligada ao código exato que roda. Como evidência, quatro aplicações exercitam acesso, três delas também consistência, variantes inválidas são recusadas, e custo, reuso e CUDA foram medidos. O limite principal: as garantias dependem da base de confiança T1 a T3, e as operações pontuais ainda são mais lentas que em SQL. Obrigado.`,
 sources:[sources.artifact]
},
{
 id:'metodo',title:'Três perguntas de pesquisa',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · problema de pesquisa</p><h2>Três perguntas de pesquisa</h2><div class="metodo-grid"><section class="metodo-card">${metodoPictogram(1)}<p class="metodo-n">RQ1</p><h3>O que fica garantido sobre o programa que roda, e sob quais premissas?</h3><p><strong>Como:</strong> especificação e teoremas sobre as funções executáveis.</p></section><section class="metodo-card">${metodoPictogram(2)}<p class="metodo-n">RQ2</p><h3>As provas impõem acesso e consistência, e recusam quem viola as regras?</h3><p><strong>Como:</strong> aplicações certificadas e variantes inválidas direcionadas.</p></section><section class="metodo-card">${metodoPictogram(3)}<p class="metodo-n">RQ3</p><h3>Quanto custa a execução certificada, e quanto o reuso e a GPU mudam isso?</h3><p><strong>Como:</strong> experimentos nativos com resultados e estados conferidos.</p></section></div>`,
 bottom:'Objetivo geral: implementar e avaliar o serviço, com ligação explícita entre certificado, execução e publicação.',
 notes:`As três perguntas de pesquisa do artigo. RQ1: o que fica garantido sobre o programa que roda e o estado que publica, e sob quais premissas? Respondida pela arquitetura e pelas garantias, com especificação e teoremas sobre as próprias funções executáveis do banco. RQ2: as provas impõem permissão em cada acesso e consistência na publicação, recusando quem viola as regras? Construí aplicações certificadas e variantes inválidas, cada uma feita para quebrar uma obrigação específica. RQ3: quanto custa a execução certificada, e quanto preparar o programa uma vez para reutilizá-lo e a execução opcional na placa gráfica, a GPU, mudam esse custo? Os números vêm dos experimentos retidos no repositório.`,
 sources:[sources.evidence,sources.proofs]
},
{
 id:'b-sql',title:'Por que não usar apenas PostgreSQL?',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · mecanismos existentes</p><h2>Por que não usar<br>apenas PostgreSQL?</h2><table class="data-table"><thead><tr><th>Mecanismo</th><th>O que oferece</th></tr></thead><tbody><tr><td><strong>Privilégios / RLS</strong></td><td>Restringem operações e linhas acessíveis.</td></tr><tr><td><strong>Restrições / gatilhos</strong></td><td>Verificam integridade e regras da aplicação.</td></tr><tr><td><strong>Certificado JayDB2</strong></td><td>Estabelece proposições sobre estados e caminhos<br>do programa antes de sua execução.</td></tr></tbody></table><p class="small spaced">Há alternativas convencionais para várias políticas demonstradas.<br>O experimento investiga a interface de programas certificados e seu custo.</p>`,
 bottom:'PostgreSQL RLS filtra linhas. A recusa de um certificado tem uma interface diferente.',
 notes:'Privilégios, RLS e gatilhos resolvem muitos problemas reais e não são apresentados como incapazes de proteger dados. Para tabelas separadas por dono, privilégios são uma alternativa especialmente próxima. O diferencial estudado é a entrega de uma prova de proposições sobre todos os estados e caminhos cobertos do programa, incluindo regras de publicação e protocolos mais específicos. O custo adicional é grande no protótipo. O benchmark com RLS tem outra interface: filtrar linhas e recusar a admissão não são o mesmo comportamento. Não há justificativa para dizer que o JayDB2 substitui esses mecanismos em todos os cenários.',
 sources:[sources.evidence,{label:'PostgreSQL: RLS',url:'https://www.postgresql.org/docs/16/ddl-rowsecurity.html'},{label:'PostgreSQL: privilégios',url:'https://www.postgresql.org/docs/16/ddl-priv.html'}]
},
{
 id:'b-prova',title:'Como ler o alvo de um certificado',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · prova e esforço</p><h2>Como ler o alvo de um certificado</h2><figure class="code-figure certificate-figure"><img src="assets/client-certificate.svg" alt="Trecho literal da declaração certificate: recebe contexto, argumentos, código, estado válido, identidade presente e profundidade n; produz SafetyTrace da execução real."/><figcaption>Declaração literal · applications/rls/ClientProof.bend · quebras de linha para leitura</figcaption></figure><p class="small spaced">Dado um estado válido, a prova cobre os prefixos da execução em <code>SafetyTrace</code>.<br>A terminação é uma obrigação adicional. Na preparação, contexto e argumentos também são universais.</p><p class="small spaced">Linhas locais de programa / prova: disponibilidade ${pt(value('IndexedClientLines'),0)} / ${pt(value('IndexedProofLines'),0)},<br>vouchers ${pt(value('VoucherClientLines'),0)} / ${pt(value('VoucherProofLines'),0)}, notas ${pt(value('RlsClientLines'),0)} / ${pt(value('RlsProofLines'),0)},<br>simulação ${pt(value('SimulationClientLines'),0)} / ${pt(value('SimulationProofLines'),0)}. Bibliotecas e provas de domínio ficam fora dessas contagens.</p>`,
 bottom:`Contagem de linhas não mede produtividade nem dificuldade.`,
 notes:`O trecho vem da declaração certificate da aplicação de notas. Os parâmetros ctx, args e code identificam o pedido. O parâmetro s é um estado arbitrário, valid exige sua validade e identity exige a presença da identidade. A profundidade n também é arbitrária. O resultado SafetyTrace fala de S.execute, a execução real. Um certificado ordinário fixa contexto e argumentos; a preparação exige uma prova universal também nesses parâmetros. A terminação tem declaração separada. As contagens locais excluem bibliotecas e provas de domínio e não estimam esforço nem produtividade de LLMs.`,
 sources:[sources.laws,sources.evidence,source('Certificado de notas','applications/rls/ClientProof.bend')]
},
{
 id:'b-resposta',title:'E se a resposta se perder?',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · vouchers e repetição</p><h2>E se a resposta se perder?</h2>${retryFigure()}<p class="small diagram-note">Uma entrada conflitante é recusada. Retirar voucher e recibo encerra a proteção do ID.<br>Testes nativos cobrem perda de resposta e reabertura após publicação durável.</p>`,
 bottom:'A aplicação define o protocolo. O cliente não repete escritas silenciosamente.',
 notes:'A perda de resposta pode ocorrer depois de o banco publicar a transação. Repetir uma emissão comum poderia duplicar um efeito. A aplicação de vouchers liga o ID do pedido à entrada exata e ao resultado retido. Um pedido idêntico, ainda autorizado, retorna esse resultado sem repetir a emissão. Uma entrada diferente com o mesmo ID é recusada. O protocolo inclui retirada explícita, que remove o voucher e o recibo e termina a proteção daquele ID. Os testes matam o serviço após publicação durável e verificam o comportamento na reabertura. Isso é evidência de cenário e não uma prova completa de falhas de armazenamento.',
 sources:[sources.voucher]
},
{
 id:'b-calculo',title:'O que a simulação calcula?',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · aplicação de simulação</p><h2>O que a simulação calcula?</h2><div class="split walk-split"><ol class="walk-steps"><li><strong>Lê três parâmetros do usuário</strong>Semente, tendência e volatilidade, na linha dele.</li><li><strong>Roda N caminhos independentes</strong>Cada um começa em 1.000.000 e, a cada passo, soma a tendência e uma variação pseudoaleatória.</li><li><strong>Junta os resultados</strong>Soma, máximo, quantos terminaram acima do valor inicial e número de caminhos.</li><li><strong>Grava o resumo</strong>Só na linha do próprio usuário.</li></ol><figure>${simulationWalkFigure()}<figcaption>Exemplo com a fórmula do programa, em escala pequena.</figcaption></figure></div>`,
 bottom:'Os passos 2 e 3 são o trecho marcado com !, que pode ir para a GPU. Carga reproduzível, não um modelo financeiro calibrado.',
 notes:`A simulação é uma aplicação, e a GPU em que ela roda é real. O programa lê do banco três parâmetros do usuário: semente, tendência e volatilidade. Depois roda muitos caminhos independentes: cada um começa em um milhão e, a cada passo, soma a tendência e uma variação pseudoaleatória. No fim, junta tudo em quatro números: a soma, o máximo, quantos terminaram acima do valor inicial e o número de caminhos. E grava esse resumo na linha do próprio usuário. O gráfico mostra oito caminhos de trinta e dois passos; na maior carga medida são ${pt(value('SimulationLargestPaths'),0)} caminhos de ${pt(value('SimulationLargestSteps'),0)} passos, cerca de um bilhão de passos. Os caminhos não dependem uns dos outros, por isso o cálculo se divide bem entre os núcleos da CPU ou na GPU. Os números são inteiros de 32 bits, e a soma é módulo dois elevado a trinta e dois. A prova cobre o acesso aos dados e a terminação; o resultado numérico é testado contra Python e NumPy, não provado.`,
 sources:[sources.simulation,source('Programa da simulação','applications/simulation/Client.bend')]
},
{
 id:'b-simulacao',title:'E6: tabela completa e método',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · E6 em detalhe</p><h2>E6: tabela completa e método</h2><p class="small" style="margin-top:18px">Medianas em ms de chamadas completas. CPU-1, CPU-16 e CUDA são backends do JayDB2.</p>${simulationTable()}<div class="split" style="margin-top:30px;gap:60px"><p class="micro"><strong>Amostragem.</strong> ${pt(value('SimulationSessionCount'),0)} sessão por backend, ${pt(value('SimulationWarmups'),0)} aquecimento excluído, ${pt(value('SimulationRepeats'),0)} amostras por célula. ${E.GpuDevice} sem clock fixo, também usada pelo desktop. Processo e dispositivo novos a cada pedido. Limite = cancelamento real; não executado = após limite anterior.</p><p class="micro"><strong>Comparação.</strong> Armazenamento volátil: RAM / TEMP / :memory:. PL/pgSQL interpretado e CTE recursiva não foram feitos para cálculo numérico; SQL sem admissão por prova ou autenticação equivalentes. Preparação separada (ms): ${pt(value('SimulationCpuOnePreparationMs'),0)} / ${pt(value('SimulationCpuSixteenPreparationMs'),0)} / ${pt(value('SimulationCudaPreparationMs'),0)}.</p></div>`,
 bottom:`Resultados e estados completos conferidos com oráculos Python/NumPy fora do tempo medido. Memória GPU reservada: ${pt(value('GpuCorpusMiB'),0)} MiB.`,
 notes:`A tabela completa mostra todas as medianas. Em JayDB2, o tempo inclui codificação, transporte, autenticação, conferência dos artefatos, início de processo e dispositivo, publicação e decodificação. Em SQL inclui a execução no banco e a leitura do resultado, sem função externa em Python. Todos usam armazenamento volátil. Há uma sessão, um aquecimento excluído e ${pt(value('SimulationRepeats'),0)} amostras por célula. A preparação é medida à parte, com uma observação. A GPU não tinha clock fixo e também atendia o desktop. Os tempos esgotados não são extrapolados. Um worker GPU persistente mudaria os resultados das chamadas pequenas e é trabalho futuro.`,
 sources:[sources.compute,sources.simulation]
},
{
 id:'b-reproducao',title:'Como reproduzir os resultados',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · medição e reprodução</p><h2>Como reproduzir os resultados</h2><div class="split"><section><h3>Ambiente</h3><p class="spaced">Intel i7-11700K, Linux, ext4.<br>3,6 GHz nominal, turbo desligado.<br>Um cliente; E1–E5: uma thread, GPU off.</p><p class="small muted spaced">Bend 2.0.39, Rust 1.98.0,<br>Node 24.19.0, Clang 19.1.1.</p></section><section><h3>Amostras e fronteiras</h3><p class="spaced">E1–E3: três sessões.<br>E5: ${pt(value('ScalingSessionCount'),0)} sessão, ${pt(value('ScalingSamples'),0)} amostras por ponto.<br>E6: CPU-1/CPU-16/CUDA e SQL.<br>Inicialização e conferência fora do tempo.</p><p class="small muted spaced">E1–E5 JayDB2: quadro pré-codificado até resposta completa.<br>E6 JayDB2: inclui codificação e início do worker/GPU.<br>SQL: execute(...).fetchall(), incluindo driver.</p></section></div><p class="small spaced"><a href="${repo}/blob/main/paper/README.md" target="_blank" rel="noopener">github.com/j0taaa/jaydb2 · paper/README.md</a><br>JSONs, respostas, hashes e comandos ficam em paper/evidence/.</p>`,
 bottom:'Medições retidas no repositório, com dados e respostas conferidos.',
 notes:'Os comandos e os dados brutos estão no guia do artigo. Os arquivos retêm metadados, versões e fingerprints de fonte e executável. A política de CPU foi salva, alterada e restaurada com conferência. E1 a E3 possuem três sessões independentes. E5 tem uma única sessão e populações ascendentes. As medidas incluem resultados diferentes de serialização em JayDB2 e nos drivers SQL, por isso são comparações de caminho completo. Os tempos de checagem e compilação se sobrepõem e não devem ser somados. As observações lentas foram mantidas. E6 inclui codificação e decodificação; usa uma sessão, preparação separada, armazenamento volátil e GPU sem clock fixo. NumPy 2.5.4 valida os oráculos; driver e NVRTC vêm dos artefatos registrados. Os dados são os experimentos retidos.',
 sources:[sources.evidence,sources.artifact]
},
{
 id:'b-verificador',title:'E se o verificador estiver errado?',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · base de confiança</p><h2>E se o verificador estiver errado?</h2><div class="qa-list"><section><h3>É uma premissa explícita (T1), não um teorema</h3><p>Um erro no verificador poderia aceitar uma prova falsa. O trabalho não esconde isso: a base de confiança lista os verificadores.</p></section><section><h3>Dois verificadores precisam concordar</h3><p>O verificador do Bend e o núcleo BendTT, pequeno e com consistência formalizada em Lean, conferem cada prova. Como vêm do mesmo projeto, a concordância reduz o risco, mas não é evidência independente.</p></section><section><h3>Provas falsas precisam falhar no lugar certo</h3><p>${pt(value('NegativeFixtures'),0)} provas deliberadamente falsas são recusadas, cada uma na obrigação prevista, nos dois verificadores.</p></section></div>`,
 bottom:'A superfície de ataque deixa de ser todo o código das aplicações e passa a ser uma base pequena e listada.',
 notes:'Sim, se o verificador tiver um erro, uma prova falsa poderia passar. Isso é a premissa T1, declarada. Para reduzir o risco, dois verificadores conferem cada prova, e um deles é um núcleo pequeno com consistência provada em Lean. Os dois vêm do mesmo projeto, então a concordância reduz o risco, mas não é evidência independente. Além disso, centenas de provas falsas precisam ser recusadas exatamente na obrigação esperada. O ganho é que, em vez de confiar em todo o código de todas as aplicações, confio numa base pequena e conhecida.',
 sources:[sources.proofs]
},
{
 id:'b-lei',title:'E se a lei estiver errada?',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · especificação</p><h2>E se a lei estiver errada?</h2><div class="qa-list"><section><h3>O certificado garante a lei como foi escrita</h3><p>Uma lei incompleta ou errada é cumprida exatamente como está. A responsabilidade passa a ser escrever a lei certa.</p></section><section><h3>Ler a lei é mais fácil que auditar programas</h3><p>A lei da aplicação de notas tem poucas linhas e vale para todo programa futuro; não é preciso revisar cada programa.</p></section><section><h3>Variantes negativas mostram que a lei não é vazia</h3><p>Programas que leem a nota de outro usuário ou deixam o diretório incoerente são recusados na obrigação prevista.</p></section></div>`,
 bottom:'Não há garantia de que a lei esteja completa; há garantia de que nenhum programa aceito a viola.',
 notes:'O certificado prova que o programa respeita a lei como ela foi escrita. Se a lei estiver errada ou incompleta, ela será cumprida assim mesmo. Mas a lei é curta, escrita uma vez, e vale para todos os programas; revisar a lei é muito mais fácil do que auditar cada programa. As variantes negativas mostram que as leis não são vazias: os erros previstos são recusados.',
 sources:[sources.laws,sources.rls]
},
{
 id:'b-operacao',title:'Concorrência, falhas e disponibilidade',backup:true,seconds:0,
 html:`<p class="kicker">Perguntas · operação</p><h2>Concorrência, falhas e disponibilidade</h2><div class="qa-list"><section><h3>Concorrência</h3><p>O protótipo executa um pedido por vez, na ordem de chegada. Isso simplifica a atomicidade; isolamento concorrente fica para trabalho futuro.</p></section><section><h3>Durabilidade e falhas</h3><p>Com armazenamento durável, o novo estado é gravado e sincronizado no disco antes da resposta. Perda de resposta e reinício são testados nos vouchers, mas não há teorema geral de recuperação após falhas.</p></section><section><h3>Disponibilidade</h3><p>A terminação é lógica, sem limite de tempo; como o serviço é serial, um pedido lento atrasa os demais. Disponibilidade não está entre as garantias.</p></section></div>`,
 bottom:'Esses pontos estão fora dos teoremas e aparecem nas limitações do artigo.',
 notes:'O protótipo é serial: um pedido por vez, o que simplifica a atomicidade. Com armazenamento durável, o estado é sincronizado no disco antes da resposta, e os cenários de resposta perdida e reinício são testados nos vouchers, mas não há teorema geral de recuperação após falhas. A terminação é lógica, sem limite de tempo, então um pedido lento atrasa os outros; disponibilidade não está entre as garantias. Tudo isso está nas limitações.',
 sources:[sources.artifact,sources.voucher]
},
{
 id:'declaracao-ia',title:'Uso de inteligência artificial',backup:true,seconds:0,
 html:`<p class="kicker">Declaração de autoria assistida</p><h2>Uso de inteligência artificial</h2><div class="split disclosure" style="grid-template-columns:1fr 1fr 1fr;gap:55px"><section><h3>Claude Opus 5.5</h3><p>Anthropic<br>Planejamento, revisões técnicas,<br>código e provas,<br>redação do artigo.</p></section><section><h3>GPT-6.1 Sol</h3><p>OpenAI<br>Código, provas e testes,<br>scripts de medição,<br>artigo e slides.</p></section><section><h3>Kimi K3.1 Pro</h3><p>Moonshot AI<br>Revisão do artigo<br>e dos slides.</p></section></div><p class="lead spaced-lg">Todos os testes do JayDB2 foram escritos<br>pelos assistentes, sob minha direção.</p><p class="small spaced">Revisei todo o conteúdo e respondo por ele. As medições vêm de experimentos executados.<br>As ilustrações dos slides foram geradas com a ferramenta de imagens da OpenAI.</p>`,
 bottom:'Regulamento TCC CC: declaração de ferramentas, finalidade e partes com contribuição de IA.',
 notes:`Usei três assistentes de IA sob minha direção. O Claude Opus 5.5, da Anthropic, ajudou no planejamento, nas revisões técnicas, no código, nas provas e na redação do artigo. O GPT-6.1 Sol, da OpenAI, ajudou com código, provas, testes, medições, artigo e slides. O Kimi K3.1 Pro, da Moonshot AI, ajudou a revisar artigo e slides. Todos os testes foram escritos pelos assistentes, sob minha direção, e as ilustrações dos slides foram geradas com a ferramenta de imagens da OpenAI. Eu respondo pelo conteúdo; as medições vêm de experimentos executados.`,
 sources:[sources.ai]
}
];
window.JAYDB2_SLIDES=slides;
