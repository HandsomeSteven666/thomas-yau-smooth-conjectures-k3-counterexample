# 单值弱相位方案的逐项核对

2026 年 12 月 26 日 · 研究记录 · 未经独立同行评审

[中文稿](weak-grading-zh.pdf) · [English manuscript](weak-grading-en.pdf) · [分节证明及示意图](source/weak/)

## 核对的版本

Cooper 和 Wolfson 的 [arXiv:1606.02691v3](https://arxiv.org/pdf/1606.02691v3) 标于 2016 年 9 月 15 日。下表只讨论该版本的明确条件，没有给作者归加更强的论断。检索到 arXiv 及相关索引记录，未核实到已消除以下问题的修订版。

| 原稿位置 | 可重复的检验 | 结论 |
|---|---|---|
| 定义 5.1、5.16，命题 5.17，定理 5.33、5.34 | 在零转数八字曲线上走三遍，分别接正负各一圈。节点弱导数迫使 $3(\beta_- -\beta_+)+2\pi=0$。 | 参数源上有光滑提升，像上无单值弱提升。横截扰动给出曲率、相位及其弱导数均一致受控的近似列。紧性失败针对所选提升有一致界的解释。 |
| 引理 5.32，式 (5.43) 到 (5.44) | 固定圆上在短弧间快速交替取 $0,\pi$。 | 正弦和余弦同时弱趋于零。不存在实函数给出两个极限。 |
| 定义 10.2，定理 10.4 | 光滑圆角正方形趋于正方形。 | 极限的一阶变分含原子。单靠质量和边界质量界不能保证定义所需的 $(H_2)$。 |
| 式 (10.2) | 两个反向同心圆。 | 紧性只保证质量下半连续。未声称这就是该预印本的正则化流。 |
| 命题 11.2，引理 11.3 | 平坦环面的六射线整数交汇网。相位可落在任意短的区间内。 | 实际相位的线性弱导数为零，磨光梯度平方积分却至少按 $\eta^{-1}$ 发散。按相位模 $\pi$ 穷尽全部候选分组，不能分解成有限个校准闭流。 |
| 定理 13.1、推论 13.2、定理 13.4、推论 13.5、猜想 13.6 | K3 上的 $(-4)$ 格及高维平坦例子。 | 在指定的整数重数闭流定义下，即使把类写在实同调中，也无法以任何相位的特殊拉格朗日整闭流生成所给非零类。 |

单独证伪命题 11.2 并不说明该交汇网一定来自特定的正则化演化。第 4 节的同调例子独立于这一局部问题。它们阻止在所有这类浸入上同时实现保同调和无穷时间分解。定理 13.3 的初值要求嵌入，本文没有给出该定理的反例。Joyce 猜想 3.34 还要求 Floer 无障碍、界链及一般性假设，该稿的例子并未证明满足这些要求。

## 原始资料与查漏

- [Menne 定义 8.3 和评注 8.26、8.31](https://arxiv.org/abs/1411.3287v1) 已指出一般函数的线性弱导数不足以控制复合或余面积公式。本稿将该问题落实在拉格朗日实际相位上，并核对任意预先给定的有限个矩条件。
- [Schoen–Wolfson 命题 2.3](https://arxiv.org/abs/math/0008244v2) 给出球面到四维辛流形的拉格朗日浸入准则。[Wolfson 2005](https://doi.org/10.4310/jdg/1143651771) 和 [Lai–Lin–Schaffler 命题 3.1 及评注 3.7](https://arxiv.org/abs/2001.00202v3) 是 K3 格障碍的已知来源。这里另选周期平面使全部相关周期直接为零。
- [arXiv 16 组附加检索](checks/weak-arxiv-queries.tsv) 取回 432 项，按带版本的标识去重后 [407 项](checks/weak-arxiv.tsv)。其中一组宽泛查询只取前 200 项。[GitHub 43 组查询](checks/weak-github.tsv) 的 112 个链接去重得 104 个。原始服务核验另见[索引响应](checks/flow-other.tsv)，其中有受限、未命中及仅返回通用页面的来源。没有将检索无结果解释成未发表的证明。
- [OpenAI 的驻定整 varifold 稿](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Almost-everywhere-regularity-of-stationary-integral-varifolds-September-23-2026/build/sections/introduction.tex) 研究正则性。[Google DeepMind 的 Varifold 文件](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/MeasureTheory/Geometric/Varifold.lean) 包含形式化定义等。这些材料没有提供处理本文单值分级问题的现成定理。Anthropic 的相应代码检索也没有发现可复核的证明。

## 记录与复算

[检查程序](checks/weak-check.py)和[输出](checks/weak-verification.txt)使用整数与有理数核验 481 组交汇数据，包括更高阶矩、端点奇偶性和本原性。另检查到复维 10 的外代数单项式、三重重合的整除条件及双语源码的一致性。这些有限核验不能代替一般证明。

在 source 目录下对 weak-grading-zh.tex、weak-grading-en.tex 各运行三遍 XeLaTeX 即可编译，使用 Noto CJK 和 TikZ。
