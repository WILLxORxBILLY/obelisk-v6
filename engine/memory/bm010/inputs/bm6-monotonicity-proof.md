# BM-006 balanced protocol selection by model-preserving maps

Let delta(s,lambda) be the common-three-state 24-table distance. These arguments
apply to arbitrary competitors, without centering or stationarity assumptions.

## Preparation strength

For 0<lambda2<=lambda1, scale every response expectation Q by k=lambda2/lambda1.
This preserves Q in [-1,1] and maps every probability p to 1/2+k(p-1/2).
It maps the target at lambda1 exactly to the target at lambda2 and scales the
maximum error by k. Hence

    delta(s,lambda2) <= (lambda2/lambda1)*delta(s,lambda1).

Thus lambda=1/2 maximizes distance over the permitted preparation range.

## Gate retention

For 0<s2<=s1, let k=s2/s1. Given an arbitrary competing model, let pi_bar be the
average of its four preparation distributions. Replace both gates by

    U'=k U+(1-k) 1 pi_bar, V'=k V+(1-k) 1 pi_bar.

These are stochastic and use the same three states. The reset probe probability
is the average of the four no-gate probabilities. The target average is 1/2,
so its deviation is at most the model's maximum table error epsilon. A gate
probability becomes a convex mixture of the old gate probability and this reset
probability. The target becomes the same mixture of its old gate probability
and 1/2, exactly the s2 target. Thus every error remains <=epsilon, and no-gate
probabilities are unchanged.

    delta(s2,lambda) <= delta(s1,lambda).

Therefore a maximizing balanced protocol throughout the permitted
individual-word/common-model separation interval is

    s=3^(-1/4), lambda=1/2.

This does not prove uniqueness, does not determine the exact distance at that
point, and does not compare asymmetric retentions a,b.
