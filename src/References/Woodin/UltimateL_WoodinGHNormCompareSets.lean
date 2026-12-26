import UltimateL_WoodinGHNormVirtualPack

/-! Compare two actual real sets read from the certificate without
exposing the sets as free parameters. Each side can have its own
name formula, including a formula evaluated in a signed pullback. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def cmpImp {k} (a b : Rt_form_m k) : Rt_form_m k := .neg (.conj a (.neg b))
private noncomputable def cmpIff {k} (a b : Rt_form_m k) : Rt_form_m k := .conj (cmpImp a b) (cmpImp b a)
private theorem cmp_imp_eval {k} {R O : M.Domain} (a b : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d O R (cmpImp a b) v ↔ (Rt_truth_d O R a v → Rt_truth_d O R b v) :=
  ⟨fun h x => Classical.byContradiction fun y => h ⟨x,y⟩,fun h p => p.2 (h p.1)⟩
private theorem cmp_iff_eval {k} {R O : M.Domain} (a b : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d O R (cmpIff a b) v ↔ (Rt_truth_d O R a v ↔ Rt_truth_d O R b v) := by
  simp only [cmpIff,Rt_truth_d,cmp_imp_eval]
  exact iff_iff_implies_and_implies.symm

/-- Existence of one genuine signed code reducing the literal left
read to the literal right read. The fixed arithmetic oracle is kept
across both virtual lanes. -/
noncomputable def ghNormCompareSets_t {k} (left right : Rt_form_m (k+1))
    (p q : Fin k) (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  .existsR (.conj (gh_rt_decode_m (ghNormVirtualPack_t right p q) ok id Fin.succ)
    (.forallR (cmpIff
      (kc_rt_rename_m (ghNormVirtualPack_t left p q) (Fin.cases 0 (fun i => i.succ.succ)))
      (gh_rt_decode_m (ghNormVirtualPack_t right p q) ask id (fun i => i.succ.succ)))))

theorem gh_norm_signed_compare_exact {b : Basis M} {R f g H A X Y : M.Domain}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (hr : M.MemberSubset H R) (ar : M.MemberSubset A R)
    (xr : M.MemberSubset X R) (yr : M.MemberSubset Y R)
    {k} (p q : Fin k) (v : Fin k → M.Domain) (vf : v p = f) (vg : v q = g)
    (vr : ∀ i, M.mem (v i) R) {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask)
    (left right : Rt_form_m (k+1))
    (readL : ∀ z, M.mem z R → (M.mem z X ↔
      Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R left (Fin.cases z v)))
    (readR : ∀ z, M.mem z R → (M.mem z Y ↔
      Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R right (Fin.cases z v))) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormCompareSets_t left right p q ok ask) v ↔
      GhSignedReducible Z R b.T X Y := by
  let pack := ghNormPackedLanes Z b.w R f g A
  let O := pack H
  let l := ghNormVirtualPack_t left p q
  let r := ghNormVirtualPack_t right p q
  have hl := gh_norm_virtual_pack_exact Z basis.reals idx ar hr xr p q v vf vg vr left readL
  have hr' := gh_norm_virtual_pack_exact Z basis.reals idx ar hr yr p q v vf vg vr right readR
  have cd (d : M.Domain) (dr : M.mem d R) :
      Rt_truth_d O R (gh_rt_decode_m r ok id Fin.succ) (Fin.cases d v) ↔
        Rt_truth_d (pack Y) R ok (Fin.cases d v) := by
    let s : Fin (k+1) → M.Domain := Fin.cases d v
    have eq : s ∘ Fin.succ = v := funext fun _ => rfl
    have val := gh_rt_decode_truth r ok id Fin.succ s
      (fun z zr => by simpa only [eq] using hr' z zr) (Fin.cases dr vr)
    exact val
  have point (d z : M.Domain) (dr : M.mem d R) (zr : M.mem z R) :
      Rt_truth_d O R (cmpIff (kc_rt_rename_m l (Fin.cases 0 (fun i => i.succ.succ)))
        (gh_rt_decode_m r ask id (fun i => i.succ.succ))) (Fin.cases z (Fin.cases d v)) ↔
      (M.mem z (pack X) ↔ Rt_truth_d (pack Y) R ask (Fin.cases z (Fin.cases d v))) := by
    let s : Fin (k+2) → M.Domain := Fin.cases z (Fin.cases d v)
    let τ : Fin (k+1) → Fin (k+2) := Fin.cases 0 fun i => i.succ.succ
    have e₀ : s ∘ τ = Fin.cases z v := funext (Fin.cases rfl (fun _ => rfl))
    have e₁ : s ∘ (fun i : Fin k => i.succ.succ) = v := funext fun _ => rfl
    have val := gh_rt_decode_truth r ask id (fun i => i.succ.succ) s
      (fun z zr => by simpa only [e₁] using hr' z zr) (Fin.cases zr (Fin.cases dr vr))
    have vl := kc_rt_rename_truth_l l τ O R s
    rw [e₀] at vl
    exact (cmp_iff_eval _ _ s).trans (iff_congr (vl.trans (hl z zr).symm) val)
  constructor
  · rintro ⟨d,dr,valid,agree⟩
    obtain ⟨V,dv⟩ := (parser.valid Y d yr dr).mp ((cd d dr).mp valid)
    have vR := gh_norm_signed_cell_subset dv
    have sx := parser.packSubset X xr
    have sv := parser.packSubset V vR
    have eq : pack X = pack V := Z.1.eq_of_same_members (pack X) (pack V) fun z => by
      have reads (zr : M.mem z R) := ((point d z dr zr).mp (agree z zr)).trans
        (parser.read Y d V yr dv z zr).symm
      exact ⟨fun h => (reads (sx z h)).mp h,fun h => (reads (sv z h)).mpr h⟩
    exact (parser.packInj X V xr vR eq).symm ▸ gh_norm_signed_code_cell_sound Z dv
  · intro red
    obtain ⟨d,dv⟩ := gh_norm_signed_code_cell_complete Z basis idx red
    exact ⟨d,dv.1,(cd d dv.1).mpr ((parser.valid Y d yr dv.1).mpr ⟨X,dv⟩),
      fun z zr => (point d z dv.1 zr).mpr (parser.read Y d X yr dv z zr)⟩

#print axioms gh_norm_signed_compare_exact
end UltimateL.Intro.RankMarker