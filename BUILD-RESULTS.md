# 验收记录 / Verification record

- 本地 Windows，Lean **4.14.0**（commit 410fab728470），加载同级 Enter-Lean.ps1。实际执行 **.\verify.ps1 -Clean**，退出码 **0**。先删本项目十个已知 .olean，然后按 C8 → C10、各自 Model → Seed → Core → Leaf → Main 逐模块编译；再独立运行 Audit.lean。每次单进程、-j1 -M1024 --trust=0；调用前等现有 Lean 进程退出，不终止别的任务。
- 实测峰值工作集（MiB）：C8-Model 132.32、Seed 151.61、Core 209.12、Leaf 129.43、Main 127.96；C10-Model 133.06、Seed 165.11、Core 153.05、Leaf 130.15、Main 128.18；Audit 115.89。整体峰值 **209.12 MiB**。
- 源码扫描和导入白名单通过；**93 条**内核依赖审计（原 C8 42 条、新 C10 51 条），只出现 propext、Classical.choice、Quot.sound 的子集，两条主定理均只用这三项标准公理。分别列出了 21 条八圈族路径及 28 条十圈族路径。
- 独立 Python 标准库验证退出 0：八圈侧保留 15 边、3 桥、16,200 个宿主八圈边集、21 份路径以及六种宿主的跨部点对测试。十圈侧核对 21 边、两叶、28 份路径，并在 7×7、8×7、7×8、8×8、9×10、12×16 上独立核查所有跨部点对；另保留直接复制八圈起始图不能得到十圈饱和图的负对照。
- 两份最终 XeLaTeX PDF 均为 A4 四页，八页均逐页目视检查；无裁切、重叠、缺字，日志无 Overfull 或 Missing character，文字可抽取、字体嵌入。两份十圈路径表均与 Lean 中的 28 条路径逐条一致。署名 thriller1982 不变。
- optional-check.cjs 与 optional-results.jsonl 的原始字节保持不变。14 边穷举仍是可选计算，不是 Lean 下界，也不进入标准验证流程。
