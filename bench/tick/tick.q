/ REL-TICK-BENCH q reference: q tick.q <dir> ; loads <dir>/tick.csv and ref.csv, prints per query
/ TIME (min ms of 5 hot runs) and CHECK (rows, checksum) lines comparable to rel's out/*.chk.csv
d:first .z.x;
t:("JJJJ";enlist",")0:hsym `$d,"/tick.csv";
r:1!("JJ";enlist",")0:hsym `$d,"/ref.csv";
-1 "LOADED rows=",string count t;
tm:{[f] min {[f;i] s:.z.p; f[]; `long$(.z.p-s)%1000000}[f] each til 5};
rep:{[n;f;c] -1 "TIME q=",n," ms=",string tm f; v:f[]; -1 "CHECK q=",n," ",c v};
rep["proj";{select sym,price from t};{"rows=",string[count x]," sum_price=",string sum x`price}];
rep["where";{select from t where time within 36000000001 39599999999,price>0};{"rows=",string[count x]," sum_size=",string sum x`size}];
rep["notional";{t[`price]*t`size};{"rows=",string[count x]," sum=",string sum x}];
rep["last";{0!select last price by sym from t};{"rows=",string[count x]," sum_price=",string sum x`price}];
rep["bysym";{0!select notional:sum price*size,size:sum size by sym from t};{"rows=",string[count x]," sum_notional=",string[sum x`notional]," sum_size=",string sum x`size}];
rep["distinct";{distinct t`sym};{"rows=",string[count x]," sum=",string sum x}];
rep["join";{select price,sector from t ij r};{"rows=",string[count x]," sum_sector=",string sum x`sector}];
exit 0
