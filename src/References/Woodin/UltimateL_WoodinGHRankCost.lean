import UltimateL_WoodinGHWilsonDerivation

/-! Pull a label on a pushforward measure back to the common
ordinal quotient. Drops then become strict ordinal comparisons. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)

set_predicate GhReadBack / ghReadBack_m (α f h) in M :=
  ⟪∀ S v i, rd_entry0_sat_l(S,v,α) → rd_entry0_sat_l(v,i,f) → rd_entry0_sat_l(S,i,h)⟫

set_predicate GhCost / ghCost_m (n P κ V α q a c) in M using Z, Z.1 :=
  ⟪∀ f, GhLabel(n,P,κ,V,f,a) → ∃ h, rd_entry0_sat_l(h,c,q) ∧ GhReadBack(α,f,h)⟫

include xs af chart in
theorem gh_back_exists (label : GhLabel (M := M) n P κ V f a) :
    ∃ h c, M.mem c δ ∧ Rd_entry_d h c q ∧ GhReadBack (M := M) α f h := by
  obtain ⟨Y,ys,ff⟩ := gh_label_function Z label
  obtain rfl := Z.1.eq_of_same_members X Y fun r => (xs r).trans (ys r).symm
  obtainₛ (point) h,hf,read := ⟪S ∈ D ↦ i ∈ κ | ∃ v, rd_entry0_sat_l(S,v,α) ∧
    rd_entry0_sat_l(v,i,f)⟫ using J
  case value =>
    intro S sd
    obtain ⟨v,vx,sv⟩ := af.2.1 S sd
    obtain ⟨i,ik,vi⟩ := ff.2.1 v vx
    refine ⟨i,ik,⟨v,sv,vi⟩,?_⟩
    rintro j ⟨u,su,uj⟩
    obtain rfl := (fn0_function_l K af).1.2 _ _ _ sv su
    exact (fn0_function_l K ff).1.2 _ _ _ vi uj
  obtain ⟨c,cd,hc⟩ := chart.function.2.2 h ((chart.space h).mpr hf)
  exact ⟨h,c,cd,hc,fun S v i sv vi => (read S i).mpr ⟨(af.bound_l sv).1,v,sv,vi⟩⟩

include xs af chart left in
theorem gh_cost_exists (ne : ∃ d, M.mem d δ) (a : M.Domain) :
    ∃ c, M.mem c δ ∧ GhCost (M := M) n P κ V α q a c := by
  by_cases hit : ∃ f, GhLabel (M := M) n P κ V f a
  case neg =>
    obtain ⟨d,dd⟩ := ne
    exact ⟨d,dd,fun f label => (hit ⟨f,label⟩).elim⟩
  obtain ⟨f,lab⟩ := hit
  obtain ⟨h,c,cd,hc,read⟩ := gh_back_exists Z chart xs af lab
  refine ⟨c,cd,?_⟩
  intro g label
  obtain ⟨k,d,_,kd,read'⟩ := gh_back_exists Z chart xs af label
  obtain ⟨B,bv,agree⟩ := gh_label_agree Z lab label
  obtain ⟨_,A,au,pull⟩ := (left B).mp bv
  have eq : c = d := by
    refine (chart.read h k c d hc kd).1.mpr ⟨A,au,?_⟩
    intro S sa
    obtain ⟨_,v,vb,sv⟩ := (pull S).mp sa
    obtain ⟨i,ik,vi,vi'⟩ := agree v vb
    exact ⟨i,ik,read S v i sv vi,read' S v i sv vi'⟩
  exact ⟨k,eq.symm ▸ kd,read'⟩

set_predicate GhExtending / ghExtending_m (U α β) in M :=
  ⟪∃ A ∈ U, ∀ S ∈ A, ∀ u v, rd_entry0_sat_l(S,u,α) → rd_entry0_sat_l(S,v,β) → u ⊆ v⟫

include ultra chart xs af ys right in
theorem gh_cost_drop (along : GhExtending (M := M) U α β)
    (ca : GhCost (M := M) n P κ V α q a c) (db : GhCost (M := M) m P κ W β q b d)
    (drop : GhLabelDrop (M := M) n m P κ V W a b) : M.mem d c := by
  obtain ⟨f,g,B,fa,gb,bw,lt⟩ := drop
  obtain ⟨h,hc,hf⟩ := ca f fa
  obtain ⟨k,kd,kg⟩ := db g gb
  obtain ⟨by',A,au,pull⟩ := (right B).mp bw
  obtain ⟨L,lu,sub⟩ := along
  obtain ⟨E,eu,ea,el⟩ := ultra.1.2.2.2 A L au lu
  refine (chart.read k h d c kd hc).2.mpr ⟨E,eu,?_⟩
  intro S se
  obtain ⟨sd,v,vb,sv⟩ := (pull S).mp (ea S se)
  obtain ⟨u,ux,su⟩ := af.2.1 S sd
  obtain ⟨r,rf,rv,i,ik,j,jk,ri,vj,ji⟩ := lt v vb
  have vf := (fn0_function_l K ((ys v).mp (by' v vb))).1
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K ((xs u).mp ux)) vf).mpr
    (sub S (el S se) u v su sv)).eq Z.1 ((ds_restrict_iff_l J (fn0_function_l K rf) vf).mpr rv)
  exact ⟨j,jk,i,ik,kg S v j sv vj,hf S u i su ri,ji⟩

#print axioms gh_back_exists
#print axioms gh_cost_exists
#print axioms gh_cost_drop
end UltimateL.Intro.RankMarker
