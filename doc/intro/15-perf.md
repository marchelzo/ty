# Performance

## Ok but is it blazingly fast??

No. The bytecode interpreter is generally slower than CPython or YARV. The JIT compiler,
on the other hand, is often an order of magnitude faster than CPython on numeric and loop-heavy
code — though it's still fairly simplistic and doesn't come close to a mature JIT like V8 or LuaJIT.


## Some data

These results should be taken with a massive grain of salt as many of the programs were machine-translated, but here are some benchmarks comparing the bytecode interpreter and JIT compiler to CPython 3.12.3 (run on an Intel Core i7-11800H, 5 timed rounds after 3 warmup iterations). Click any benchmark name to jump to its embedded source code below.

### ty vs Python (no JIT)

<table class="bench-table">
<thead>
<tr><th>Benchmark</th><th>ty</th><th>Python</th><th>Ratio</th></tr>
</thead>
<tbody>
<tr><td><a href="#src-chaos">chaos</a></td><td>89.51ms</td><td>88.41ms</td><td>~1.00x</td></tr>
<tr><td><a href="#src-fannkuch">fannkuch</a></td><td>926.35ms</td><td class="faster">368.38ms</td><td>2.51x</td></tr>
<tr><td><a href="#src-float">float</a></td><td class="faster">38.08ms</td><td>45.39ms</td><td>1.19x</td></tr>
<tr><td><a href="#src-generators">generators</a></td><td class="faster">8.26ms</td><td>14.74ms</td><td>1.78x</td></tr>
<tr><td><a href="#src-nbody">nbody</a></td><td>99.29ms</td><td class="faster">71.98ms</td><td>1.38x</td></tr>
<tr><td><a href="#src-nqueens">nqueens</a></td><td>154.91ms</td><td class="faster">92.08ms</td><td>1.68x</td></tr>
<tr><td><a href="#src-raytrace">raytrace</a></td><td>95.66ms</td><td class="faster">69.43ms</td><td>1.38x</td></tr>
<tr><td><a href="#src-recursion">recursion</a></td><td>47.40ms</td><td class="faster">36.98ms</td><td>1.28x</td></tr>
<tr><td><a href="#src-richards">richards</a></td><td>40.66ms</td><td class="faster">23.14ms</td><td>1.76x</td></tr>
<tr><td><a href="#src-spectral_norm">spectral_norm</a></td><td class="faster">48.63ms</td><td>51.87ms</td><td>1.07x</td></tr>
</tbody>
</table>

<div class="bench-summary">
<span class="label">Total time:</span> ty 1.549s &nbsp; Python 862.40ms<br>
<span class="label">Geometric mean:</span> Python 1.23x faster<br>
<span class="label">Best:</span> ty 1.78x faster (generators)<br>
<span class="label">Worst:</span> Python 2.51x faster (fannkuch)<br>
<span class="label">Wins:</span> ty 3 / Python 6 / tied 1
</div>

### ty vs Python (JIT)

<table class="bench-table">
<thead>
<tr><th>Benchmark</th><th>ty</th><th>Python</th><th>Ratio</th></tr>
</thead>
<tbody>
<tr><td><a href="#src-chaos">chaos</a></td><td class="faster">9.94ms</td><td>88.41ms</td><td>8.90x</td></tr>
<tr><td><a href="#src-fannkuch">fannkuch</a></td><td class="faster">23.77ms</td><td>368.38ms</td><td>15.50x</td></tr>
<tr><td><a href="#src-float">float</a></td><td class="faster">6.91ms</td><td>45.39ms</td><td>6.57x</td></tr>
<tr><td><a href="#src-generators">generators</a></td><td class="faster">3.60ms</td><td>14.74ms</td><td>4.10x</td></tr>
<tr><td><a href="#src-nbody">nbody</a></td><td class="faster">2.64ms</td><td>71.98ms</td><td>27.22x</td></tr>
<tr><td><a href="#src-nqueens">nqueens</a></td><td class="faster">6.76ms</td><td>92.08ms</td><td>13.62x</td></tr>
<tr><td><a href="#src-raytrace">raytrace</a></td><td class="faster">14.68ms</td><td>69.43ms</td><td>4.73x</td></tr>
<tr><td><a href="#src-recursion">recursion</a></td><td class="faster">7.56ms</td><td>36.98ms</td><td>4.89x</td></tr>
<tr><td><a href="#src-richards">richards</a></td><td class="faster">5.68ms</td><td>23.14ms</td><td>4.07x</td></tr>
<tr><td><a href="#src-spectral_norm">spectral_norm</a></td><td class="faster">2.45ms</td><td>51.87ms</td><td>21.19x</td></tr>
</tbody>
</table>

<div class="bench-summary">
<span class="label">Total time:</span> ty 83.98ms &nbsp; Python 862.40ms<br>
<span class="label">Geometric mean:</span> ty 8.79x faster<br>
<span class="label">Best:</span> ty 27.22x faster (nbody)<br>
<span class="label">Worst:</span> ty 4.07x faster (richards)<br>
<span class="label">Wins:</span> ty 10 / Python 0
</div>

## Benchmark sources

```bench-sources
chaos: perf/benchmarks/chaos.ty | perf/benchmarks_py/chaos.py
fannkuch: perf/benchmarks/fannkuch.ty | perf/benchmarks_py/fannkuch.py
float: perf/benchmarks/float_bench.ty | perf/benchmarks_py/float_bench.py
generators: perf/benchmarks/generators.ty | perf/benchmarks_py/generators.py
nbody: perf/benchmarks/nbody.ty | perf/benchmarks_py/nbody.py
nqueens: perf/benchmarks/nqueens.ty | perf/benchmarks_py/nqueens.py
raytrace: perf/benchmarks/raytrace.ty | perf/benchmarks_py/raytrace.py
recursion: perf/benchmarks/recursion.ty | perf/benchmarks_py/recursion.py
richards: perf/benchmarks/richards.ty | perf/benchmarks_py/richards.py
spectral_norm: perf/benchmarks/spectral_norm.ty | perf/benchmarks_py/spectral_norm.py
```


## Profiling Ty programs

Run `ty --prof <program>` to get a report of how much time was spent in each function. By default it samples on-CPU time at 999 Hz; pass `--prof=cpu:<Hz>` to choose a different frequency, `--prof=wall[:<Hz>]` to sample wall-clock time, or `--prof=count[:N]` to sample every Nth bytecode op deterministically (this disables the JIT). The profile is recorded to `ty-prof.data`; browse it with `ty --prof-report`, or compare two with `ty --prof-diff`. `ty --help` lists the rest of the `--prof-*` options. Below is an example of its output.

![profiler output](./prof.png)
![profiler jit summary](./prof_jit.png)
