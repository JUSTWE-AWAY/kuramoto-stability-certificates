# 确定性近方形吹胀的充分条件

**独立推导（一般有理宏态的一个特例；出处优先性未核查）。** 设有限个簇 $a$ 有正有理质量 $x_a$，总和 1；有理对称密度 $P_{ab}\in[0,1]$；相位 $\theta_a$ 的单位圆坐标可精确计算。划分簇为若干方位组 $I_g$，要求同组内全部连边，包括用于极限计数的 $P_{aa}=1$。设组质量 $X_g=\sum_{a\in I_g}x_a$，最小同组余弦 $c_g=\min_{a,b\in I_g}\cos(\theta_a-\theta_b)>0$。这个充分条件的有限图实现、压缩 Hessian 检查与实图稳定性桥接由 [KuramotoBlowup.lean](../KuramotoBlowup.lean) 和 [KuramotoMacroRational.lean](../KuramotoMacroRational.lean) 给出；七簇基线的有理数据在 [baseline_S7_rational.json](../data/baseline_S7_rational.json)。

假设精确平衡 $\sum_b x_bP_{ab}\sin(\theta_a-\theta_b)=0$，且簇 Laplacian
$$L(y)=\sum_{a<b}x_ax_bP_{ab}\cos(\theta_a-\theta_b)(y_a-y_b)^2$$
在模常数向量意义下严格正定。另外对每个簇 $a\in I_g$，要求
$$c_g X_g>2\sum_{b\notin I_g}x_bP_{ab}\max(0,-\cos(\theta_a-\theta_b)).\tag{D}$$

## 生成真实无权简单图

取一个正整数 $D$ 是所有 $x$ 与 $P$ 的分母公倍数，令 $m_a=Dx_a$ 为整数。取 $g=D\ell$（$\ell$ 正整数），$N=Dg$。顶点标记 $(a,i,v)$，$0\le i<m_a$，$v\in\mathbb Z_g$。每个簇有 $m_a g=x_aN$ 顶点。组内顶点全部相连（不含自环）。对两个不同组的簇 $a<b$，令 $k_{ab}=P_{ab}g$，连接 $(a,i,v)$ 和 $(b,j,w)$ 当且仅当 $(w-v)\bmod g\in\{0,1,\ldots,k_{ab}-1\}$；反向由无向规则给定。这是确定性规则。每个 $a$ 顶点的跨簇邻居数为 $m_b k_{ab}=Nx_bP_{ab}$；组内为完全图，故其总度数 $N\sum_b x_bP_{ab}-1$。平衡在每个实际顶点精确成立，$\delta=N\min_a d_a-1$（$d_a=\sum_bx_bP_{ab}$）。只要宏态度数 $d_*>\mu$，选择 $N$ 使 $N(d_*-\mu)\ge 1-\mu$ 就能保证 $\delta/(N-1)\ge\mu$。

## 严格模旋转稳定性

势能 Hessian 二次型 $H(v)=\sum_{\{i,j\}\in E}\cos(\theta_i-\theta_j)(v_i-v_j)^2$。每个簇对其它簇的边块双侧正则，故簇常数空间及其正交补（每簇内坐标和为零）相互 Hessian 正交。证明：Hessian 作用于簇常数向量后，在每簇仍是常数，且 Hessian 对称。簇常数分量的能量恰为 $N^2L(y)$，其仅有整图共同旋转核。

对每簇零和的 $v$，每个组的坐标和也为零。同组内完整连边贡献至少
$$c_g\sum_{i<j\in I_g}(v_i-v_j)^2=c_g NX_g\sum_{i\in I_g}v_i^2.$$
跨组正余弦边非负；负余弦边用 $(v_i-v_j)^2\le 2(v_i^2+v_j^2)$ 下界，归并于每个端点。因为各块正则，簇 $a$ 的某个顶点的负连边余弦绝对值之和正好 $N\sum_{b\notin I_g}x_bP_{ab}(-\cos(\theta_a-\theta_b))_+$。因此零均值空间的整体二次型由 (D) 严格正下界控制。两正交部分合起来，核仅为共同旋转。

由平衡和正定性，去掉整体旋转后为严格局部极小点（有限维光滑势能），因而是严格稳定平衡。若相位不全相同则非同步。

此充分条件避免通用随机 Fourier 吹胀中的谱误差，适用于近方形且同方位完整连边的情形；对微小远方卫星不一定适用。一般宏态可用原文 arXiv:2610.21271v2 Lemma 1 的吹胀路线。本文件并未声称目前已有领先宏态。
