import UltimateL_WoodinGHNamedUniform

/-! Decide whether a positive rival row really has an original rival name
for the value of the current x-source name. Cofinality and countability of
the rival assignment space put the order of the quantifiers in the correct
direction. No arbitrary witness is assumed to be a name. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α e V E m F s a U D A : M.Domain}
local_alias "Sq" => GhNamedSquare Z H w B C T Y q x y α e V E m F
local_alias "Yes" => GhNamedYes Z H w B C T Y q x y α e V E m F

-- The same L and f are retained: this is not two unrelated offers.
set_option maxHeartbeats 6000000 in
set_predicate GhBiImage / ghBiImage_m (H w B C T Y q x y α e V E m F A goal s a b) in M using J, Z, Z.1, K :=
  ⟪∃ N K₁ f back L W P U' D' YK b', goal ∈ N ∧ A ∈ N ∧
    GhNamedSquare(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,N,K₁,f,back,L,W,P,U',D',YK) ∧
    rd_entry0_sat_l(a,b',f) ∧ rd_entry0_sat_l(b,b',L) ∧ Ssat_d(U',YK,D',F,m,s,b')⟫

local_alias "Bi" => GhBiImage Z H w B C T Y q x y α e V E m F A

private theorem bi_down {goal o b : M.Domain} (go : M.mem goal o) (hit : Bi o s a b) :
    Bi goal s a b := by
  obtain ⟨N,K₁,f,back,L,W,P,U',D',YK,b',on,an,sq,old⟩ := hit
  have tn := sq.2.2.2.2.1.1
  exact ⟨N,K₁,f,back,L,W,P,U',D',YK,b',tn o on goal go,an,sq,old⟩

set_option maxHeartbeats 6700000 in
theorem gh_named_origin_alternative (hw : M.IsOmega w) (dc : Dc_d J w)
    (hc : ∀ j, M.mem j H ↔ Kh_counted_d w j) (small : M.CardinalLessOrEqual J D w) :
    (∃ b, M.mem b D ∧ ∀ goal, M.mem goal H → Bi goal s a b) ∨
    (∃ stop, M.mem stop H ∧ ∀ b, M.mem b D → ¬Bi stop s a b) := by
  classical
  by_cases stop : ∃ stop, M.mem stop H ∧ ∀ b, M.mem b D → ¬Bi stop s a b
  · exact .inr stop
  left
  have existsOne goal (gh : M.mem goal H) : ∃ b, M.mem b D ∧ Bi goal s a b :=
    Classical.byContradiction fun no => stop ⟨goal,gh,fun b bd yes => no ⟨b,bd,yes⟩⟩
  obtainₛ P₀,cup := ⟪D ∪ H⟫
  obtainₛ K₀,_rel,read := ⟪b,t ∈ P₀ | b ∈ D ∧ t ∈ H ∧ Formula.satisfies_isTransitive_iff(t) ∧
    GhBiImage(H,w,B,C,T,Y,q,x,y,α,e,V,E,m,F,A,t,s,a,b)⟫ using J
  obtain ⟨b,bd,all⟩ := gh_cofinal_hc_label Z hw dc hc small (L:=K₀)
    (fun b t h => ((read b t).mp h).2.2.2.2.1) (by
      intro t th
      obtain ⟨o,to,so,mo,_⟩ := gh_hull_support Z hw ((hc t).mp th) ((hc t).mp th)
      have oh := (hc o).mpr (gh_counted_subset Z hw to so (fun _ => id))
      obtain ⟨b,bd,hit⟩ := existsOne o oh
      exact ⟨b,o,bd,(read b o).mpr ⟨(cup b).mpr (.inl bd),(cup o).mpr (.inr oh),bd,oh,to,hit⟩,mo⟩)
  exact ⟨b,bd,fun t th => by
    obtain ⟨o,op,to⟩ := all t th
    exact bi_down Z to ((read b o).mp op).2.2.2.2.2⟩

set_option maxHeartbeats 4400000 in
theorem gh_named_unmatched_replies (hw : M.IsOmega w)
    (hc : ∀ j, M.mem j H ↔ Kh_counted_d w j) (aH : M.mem A H)
    (again : Yes s a) {stop : M.Domain} (stH : M.mem stop H)
    (block : ∀ b, M.mem b D → ¬Bi stop s a b) {goal : M.Domain} (small : Kh_counted_d w goal) :
    ∃ N K₁ f back L W P U' D' YK b', M.mem goal N ∧ M.mem A N ∧ M.mem stop N ∧
      Sq N K₁ f back L W P U' D' YK ∧ Rd_entry_d a b' f ∧ Ssat_d J U' YK D' F m s b' ∧
        ∀ b, M.mem b D → ¬Rd_entry_d b b' L := by
  obtain ⟨z,tz,sz,az,stz⟩ := gh_hull_support Z hw ((hc A).mp aH) ((hc stop).mp stH)
  have zh := gh_counted_subset Z hw tz sz (fun _ => id)
  obtain ⟨o,to,so,zo,go⟩ := gh_hull_support Z hw zh small
  obtain ⟨N,K₁,f,W,P,U',D',YK,b',⟨on,ab,back,L,sq⟩,yes⟩ :=
    again o ((hc o).mpr (gh_counted_subset Z hw to so (fun _ => id)))
  have tn := sq.2.2.2.2.1.1
  have zn := tn o on z zo
  have an := tn z zn A az
  have st := tn z zn stop stz
  exact ⟨N,K₁,f,back,L,W,P,U',D',YK,b',tn o on goal go,an,st,sq,ab,yes,
    fun b bd im => block b bd ⟨N,K₁,f,back,L,W,P,U',D',YK,b',st,an,sq,ab,im,yes⟩⟩

#print axioms gh_named_origin_alternative
#print axioms gh_named_unmatched_replies
end UltimateL.Intro.RankMarker
