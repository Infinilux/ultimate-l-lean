import UltimateL_WoodinGHHcTruthIndex

/-! All data needed to certify the natural square and finitely
many HC names can be bounded together by one hereditarily countable set. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {B C w D H P p i j k u v n : M.Domain}
variable (hw : M.IsOmega w)
include Z hw in
theorem gh_hc_square :
    ∃ P H, Oc_square_d w P w H ∧ Kh_counted_d w P ∧ Kh_counted_d w H := by
  obtain ⟨P,H,pr,sq⟩ := kc_natural_square_l Z hw
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨B,tb,small,sub,pairs⟩ := countable_pair_enclosure Z hw (hw.transitive K) ⟨id,inj⟩
  have pb : M.MemberSubset P B := by
    intro p pp
    obtain ⟨i,iw,j,jw,ij⟩ := (pr p).mp pp
    exact pairs p i j iw jw ij
  obtain ⟨C,tc,sc,_,pack⟩ := countable_pair_enclosure Z hw tb small
  refine ⟨P,H,sq,gh_counted_subset Z hw tb small pb,gh_counted_subset Z hw tc sc ?_⟩
  intro u uh
  obtain ⟨v,vp,k,kw,vk⟩ := sq.2.2.2.1.1 u uh
  exact pack u v k (pb v vp) (sub k kw) vk

include Z hw in
theorem gh_hc_family {n : Nat} (v : Fin n → M.Domain)
    (small : ∀ i, Kh_counted_d w (v i)) :
    ∃ D, Kh_counted_d w D ∧ ∀ i, M.mem (v i) D := by
  induction n with
  | zero => exact ⟨w,(gh_counted_omega_reals Z hw).1,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨D,dh,sub⟩ := ih (fun i => v i.succ) (fun i => small i.succ)
    obtain ⟨B,tb,sb,vb,db⟩ := gh_hull_support Z hw (small 0) dh
    exact ⟨B,gh_counted_subset Z hw tb sb (fun _ => id),
      Fin.cases vb (fun i => tb D db _ (sub i))⟩

#print axioms gh_hc_square
#print axioms gh_hc_family
end UltimateL.Intro.RankMarker
