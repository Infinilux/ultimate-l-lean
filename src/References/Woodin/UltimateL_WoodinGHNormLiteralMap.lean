import UltimateL_WoodinGHNormArithmeticDiagram

/-! The arithmetic code tests receive the literal real code, input and
output. Their internal names are reconstructed by the fixed f,g
pairing, not by a choice of presentations. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

noncomputable def ghNormPairAt {m} (a b p q c : Fin m) : Rt_form_m m :=
  kc_rt_rename_m ghTablePair (fun i => [a,b,p,q,c].get i)

theorem gh_norm_pair_at_truth {m} {w R O : M.Domain} (real : Baire_d J w R)
    (v : Fin m → M.Domain) (a b p q c : Fin m) (idx : Kc_index_d J w (v p) (v q))
    (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d O R (ghNormPairAt a b p q c) v ↔ GhCodePair w (v p) (v q) (v a) (v b) (v c) := by
  have eq : v ∘ (fun i : Fin 5 => [a,b,p,q,c].get i) = (fun i => [v a,v b,v p,v q,v c].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0))))))
  have h := kc_rt_rename_truth_l ghTablePair (fun i => [a,b,p,q,c].get i) O R v
  rw [eq] at h
  exact h.trans (gh_table_pair Z real idx (vr a) (vr b) (vr c))

/-- Quantify only over the name of the literal real at slot a.
The entire relation is still read with the same oracle O. -/
noncomputable def ghNormBindLiteral {m} (a p q : Fin m) (body : Rt_form_m (m+1)) : Rt_form_m m :=
  .existsR (.conj (ghNormPairAt a.succ p.succ p.succ q.succ 0) body)

theorem gh_norm_bind_literal_truth {m} {w R O n : M.Domain}
    (real : Baire_d J w R) (v : Fin m → M.Domain)
    (a p q : Fin m) (idx : Kc_index_d J w (v p) (v q))
    (vr : ∀ i, M.mem (v i) R) (code : GhCodePair w (v p) (v q) (v a) (v p) n)
    (body : Rt_form_m (m+1)) :
    Rt_truth_d O R (ghNormBindLiteral a p q body) v ↔ Rt_truth_d O R body (Fin.cases n v) := by
  have h u (ur : M.mem u R) :
      Rt_truth_d O R (ghNormPairAt a.succ p.succ p.succ q.succ 0) (Fin.cases u v) ↔ u=n :=
    by
      let s : Fin (m+1) → M.Domain := Fin.cases u v
      have check := gh_norm_pair_at_truth (O:=O) Z real s a.succ p.succ p.succ q.succ 0
        (show Kc_index_d J w (s p.succ) (s q.succ) from idx) (Fin.cases ur vr)
      change Rt_truth_d O R (ghNormPairAt a.succ p.succ p.succ q.succ 0) s ↔
        GhCodePair w (v p) (v q) (v a) (v p) u at check
      exact check.trans ⟨fun c => gh_pair_unique Z idx
        (fn0_of_function_l K ((real.2 _).mp (vr a))) idx.fst c code,fun eq => eq.symm ▸ code⟩
  exact ⟨fun ⟨u,ur,uc,yes⟩ => (h u ur).mp uc ▸ yes,
    fun yes => ⟨n,(real.2 n).mpr (fn0_function_l K code.1),
      (h n ((real.2 n).mpr (fn0_function_l K code.1))).mpr rfl,yes⟩⟩

/-- Real code c and real arithmetic names u. The map code's literal
name is reconstructed internally. -/
noncomputable def ghNormGoodLiteral_t {m} (c p q : Fin m) (u : Fin 7 → Fin m) : Rt_form_m m :=
  ghNormBindLiteral c p q (ghNormReadyMap_t p.succ q.succ
    (Fin.cases 0 (fun i => (u i).succ)))

/-- Literal graph evaluation c(x)=y. All three arguments are literal
reals; the seven arithmetic name slots belong to the fixed helper. -/
noncomputable def ghNormRunLiteral_t {m} (c x y p q : Fin m) (u : Fin 7 → Fin m) : Rt_form_m m :=
  ghNormBindLiteral c p q
    (ghNormBindLiteral x.succ p.succ q.succ
      (ghNormBindLiteral y.succ.succ p.succ.succ q.succ.succ
        (ghNormRunMap_t p.succ.succ.succ q.succ.succ.succ
          (Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (fun i => (u i).succ.succ.succ)))))))

theorem gh_norm_good_literal_exact {b : Basis M} {w R f g T A G : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    {m} (c p q : Fin m) (u : Fin 7 → Fin m) (v : Fin m → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (value : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G) :
    Rt_truth_d A R (ghNormGoodLiteral_t c p q u) v ↔ GhGoodMapCode b R (v c) := by
  obtain ⟨n,code⟩ := gh_codePair_exists Z real.1 idx
    (fn0_of_function_l K ((real.2 _).mp (vr c))) idx.fst
  have nr := (real.2 n).mpr (fn0_function_l K code.1)
  let a : Fin 8 → Fin (m+1) := Fin.cases 0 (fun i => (u i).succ)
  have ar : ∀ i, M.mem (Fin.cases n v (a i)) R := Fin.cases nr (fun i => vr (u i))
  have av : ∀ i : Fin 8, Rd_entry_d (Fin.cases n v (a i)) ([v c,b.w,R,b.T,b.U,b.V,b.E,b.d].get i) G :=
    Fin.cases (d.chart.anchors _ _ (vr c) code) value
  have vf1 : (Fin.cases n v : Fin (m+1) → M.Domain) p.succ = f := vf
  have vg1 : (Fin.cases n v : Fin (m+1) → M.Domain) q.succ = g := vg
  exact (gh_norm_bind_literal_truth Z real v c p q (vf.symm ▸ vg.symm ▸ idx) vr
    (vf.symm ▸ vg.symm ▸ code) (ghNormReadyMap_t p.succ q.succ a)).trans
    (gh_norm_arithmetic_good_map_exact (c:=v c) Z d p.succ q.succ a (Fin.cases n v) vf1 vg1 ar av)

theorem gh_norm_run_literal_exact {b : Basis M} {w R f g T A G : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    {m} (c x y p q : Fin m) (u : Fin 7 → Fin m) (v : Fin m → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (value : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G) :
    Rt_truth_d A R (ghNormRunLiteral_t c x y p q u) v ↔ Read b (v c) (v x) (v y) (v y) := by
  have rf i := fn0_of_function_l K ((real.2 _).mp (vr i))
  obtain ⟨cn,cc⟩ := gh_codePair_exists Z real.1 idx (rf c) idx.fst
  obtain ⟨xn,xc⟩ := gh_codePair_exists Z real.1 idx (rf x) idx.fst
  obtain ⟨yn,yc⟩ := gh_codePair_exists Z real.1 idx (rf y) idx.fst
  have cr := (real.2 cn).mpr (fn0_function_l K cc.1)
  have xr := (real.2 xn).mpr (fn0_function_l K xc.1)
  have yr := (real.2 yn).mpr (fn0_function_l K yc.1)
  let s : Fin (m+1) → M.Domain := Fin.cases cn v
  let t : Fin (m+2) → M.Domain := Fin.cases xn s
  let z : Fin (m+3) → M.Domain := Fin.cases yn t
  let a : Fin 10 → Fin (m+3) :=
    Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (fun i => (u i).succ.succ.succ)))
  have ar : ∀ i, M.mem (z (a i)) R := Fin.cases yr (Fin.cases xr
    (Fin.cases cr (fun i => vr (u i))))
  have av : ∀ i : Fin 10, Rd_entry_d (z (a i)) ([v y,v x,v c,b.w,R,b.T,b.U,b.V,b.E,b.d].get i) G :=
    Fin.cases (d.chart.anchors _ _ (vr y) yc) (Fin.cases (d.chart.anchors _ _ (vr x) xc)
      (Fin.cases (d.chart.anchors _ _ (vr c) cc) value))
  have read := gh_norm_arithmetic_read_map_exact (c:=v c) (x:=v x) (y:=v y) Z d
    p.succ.succ.succ q.succ.succ.succ a z vf vg ar av
  have i₀ : Kc_index_d J w (v p) (v q) := vf.symm ▸ vg.symm ▸ idx
  have b₃ := gh_norm_bind_literal_truth (O:=A) Z real t y.succ.succ p.succ.succ q.succ.succ i₀
    (Fin.cases xr (Fin.cases cr vr)) (vf.symm ▸ vg.symm ▸ yc) (ghNormRunMap_t p.succ.succ.succ q.succ.succ.succ a)
  have b₂ := gh_norm_bind_literal_truth (O:=A) Z real s x.succ p.succ q.succ i₀ (Fin.cases cr vr)
    (vf.symm ▸ vg.symm ▸ xc) (ghNormBindLiteral y.succ.succ p.succ.succ q.succ.succ
      (ghNormRunMap_t p.succ.succ.succ q.succ.succ.succ a))
  have b₁ := gh_norm_bind_literal_truth (O:=A) Z real v c p q i₀ vr (vf.symm ▸ vg.symm ▸ cc)
    (ghNormBindLiteral x.succ p.succ q.succ
      (ghNormBindLiteral y.succ.succ p.succ.succ q.succ.succ (ghNormRunMap_t p.succ.succ.succ q.succ.succ.succ a)))
  exact b₁.trans (b₂.trans (b₃.trans read))

#print axioms gh_norm_good_literal_exact
#print axioms gh_norm_run_literal_exact
end UltimateL.Intro.RankMarker