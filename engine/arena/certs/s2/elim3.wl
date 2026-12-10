(* Brute elimination for the averaged-faces lemma at n = 3 (closed route; this is its witness).
   Rings (1, a, b), faces the averages of neighbouring rings. A blind pair lies on D = T = 0, with
   D the main factor of Res_lam(f_E, f_I) and T the main factor of Res_lam(f_E, J), J the 2x2
   determinant of bins 0 and 1 of the adjugate-column-0 readings of the two sheets.
   Output (10 Dec 2026): deg_lam f_E = 5, deg_lam J = 9; D has degree (32 in a, 19 in b);
   T has degree (48 in a, 37 in b). Res_b(D, T) then has degree about 32*37 + 48*19 = 2096 in a.
   Reduce[D == 0 && T == 0 && 1 < a < b, {a, b}, Reals] does not finish in 60 s. *)
n = 3; r = {1, a, b}; f = {(1 + a)/2, (a + b)/2};
cells = Flatten[Table[{p, q}, {p, 0, n - 1}, {q, 0, p}], 1]; NN = Length[cells];
ix = AssociationThread[cells -> Range[NN]];
pencil[w_] := Module[{M = ConstantArray[0, NN], K = ConstantArray[0, {NN, NN}], i, k, nb, p, q},
  Do[{p, q} = c; i = ix[c]; k = If[w == "E", p, q];
   M[[i]] = If[p == q, 1, 2] r[[k + 1]]; nb = {};
   If[w == "E",
    If[p + 1 < n, AppendTo[nb, {f[[p + 1]], {p + 1, q}}]];
    If[q < p, AppendTo[nb, {f[[p]], {p - 1, q}}]];
    If[q + 1 <= p, AppendTo[nb, {r[[p + 1]], {p, q + 1}}]];
    If[0 < q, AppendTo[nb, {r[[p + 1]], {p, q - 1}}]],
    If[p + 1 < n, AppendTo[nb, {r[[q + 1]], {p + 1, q}}]];
    If[q < p, AppendTo[nb, {r[[q + 1]], {p - 1, q}}]];
    If[q + 1 <= p, AppendTo[nb, {f[[q + 1]], {p, q + 1}}]];
    If[0 < q, AppendTo[nb, {f[[q]], {p, q - 1}}]]];
   Do[K[[i, ix[e[[2]]]]] += 2 e[[1]]; K[[i, i]] -= 2 e[[1]], {e, nb}], {c, cells}];
  {M, K}];
{ME, KE} = pencil["E"]; {MI, KI} = pencil["I"];
S = Table[Table[(Boole[c[[1]] == k] + Boole[c[[2]] == k])/2, {c, cells}], {k, 0, n - 1}];
AE = lam DiagonalMatrix[ME] - KE; AI = lam DiagonalMatrix[MI] - KI;
lamPart[x_] := Times @@ (First /@ Select[FactorList[x], Exponent[#[[1]], lam] > 0 &]);
gE = lamPart[Cancel[Det[AE]/lam]]; gI = lamPart[Cancel[Det[AI]/lam]];
adjE = Adjugate[AE][[All, 1]]; adjI = Adjugate[AI][[All, 1]];
sE = Expand[S . (ME adjE)]; sI = Expand[S . (MI adjI)];
Jr = lamPart[Expand[sE[[1]] sI[[2]] - sE[[2]] sI[[1]]]];
R1 = Resultant[gE, gI, lam]; R2 = Resultant[gE, Jr, lam];
{Exponent[gE, lam], Exponent[Jr, lam],
 {Exponent[#[[1]], a], Exponent[#[[1]], b], #[[2]]} & /@ FactorList[R1],
 {Exponent[#[[1]], a], Exponent[#[[1]], b], #[[2]]} & /@ FactorList[R2]}
