#!/bin/sh
# The first 1e8 rows in file order of 2.parquet (as /data/tmp/patch-bench/real-export.log), as one CSV:
# time = epoch_us(Time), sym = 0-based id in Symbol order (= first-appearance order, the file is sorted by Symbol),
# price = round(Bid_Price*10000), size = Bid_Size.
set -eu
duckdb -no-agent -bail -c "SET memory_limit='10GB'; SET temp_directory='/data/tmp/rel-tick-bench/ducktmp'; SET threads=8; CREATE TABLE d AS SELECT Symbol, (row_number() OVER (ORDER BY Symbol) - 1)::BIGINT AS id FROM (SELECT DISTINCT Symbol FROM read_parquet('/home/dh/repo/tv-hask/data/2.parquet', file_row_number=true) WHERE file_row_number < 100000000); COPY (SELECT epoch_us(p.Time) AS time, d.id AS sym, round(p.Bid_Price*10000)::BIGINT AS price, p.Bid_Size AS size FROM read_parquet('/home/dh/repo/tv-hask/data/2.parquet', file_row_number=true) p JOIN d USING (Symbol) WHERE p.file_row_number < 100000000 ORDER BY p.file_row_number) TO '/data/tmp/rel-tick-bench/1e8/tick.csv' (FORMAT csv, HEADER true);"
duckdb -no-agent -bail -c "SELECT count(*) n, sum(time)::HUGEINT st, sum(price)::HUGEINT sp, sum(size)::HUGEINT ss, count(DISTINCT sym) nsym, min(time) tmin, max(time) tmax, min(price) pmin, max(price) pmax, max(size) smax, count(*) FILTER (WHERE time IS NULL OR price IS NULL OR size IS NULL OR sym IS NULL) nnull FROM read_csv('/data/tmp/rel-tick-bench/1e8/tick.csv')"
