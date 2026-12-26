import UltimateL_WoodinGHStableSequence
import UltimateL_WoodinGHPlayChoice

/-! The fine Martin measure rules out even a partial ordinal-indexed
listing of Baire space. The missing real of a sample is selected by
its least index, then the whole sequence of digits stabilizes. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)

include real in
theorem gh_avoid_sample (sub : M.MemberSubset S R) (ff : Fn0_d w S f)
    (onto : M.IsSetSurjectiveOnto J f w S) : ∃ y, M.mem y R ∧ ¬ M.mem y S := by
  obtainₛ (point) y,yf,read := ⟪i ∈ w ↦ b ∈ w | ∃ x a, rd_entry0_sat_l(i,x,f) ∧
    rd_entry0_sat_l(i,a,x) ∧ Formula.satisfies_isSuccessor_iff(b,a)⟫ using J
  case value =>
    intro i iw
    obtain ⟨x,xs,ix⟩ := ff.2.1 i iw
    have xf := (real.2 x).mp (sub x xs)
    obtain ⟨a,aw,ia⟩ := xf.2.2 i iw
    obtain ⟨b,ba,bw⟩ := real.1.1.2 a aw
    refine ⟨b,bw,⟨x,a,ix,ia,ba⟩,?_⟩
    rintro c ⟨u,d,iu,id',cd⟩
    obtain rfl := (fn0_function_l K ff).1.2 _ _ _ ix iu
    obtain rfl := xf.1.2 _ _ _ ia id'
    exact Z.1.eq_of_same_members b c fun k => (ba k).trans (cd k).symm
  refine ⟨y,(real.2 y).mpr yf,?_⟩
  intro ys
  obtain ⟨i,iw,iy⟩ := onto y ys
  obtain ⟨b,bw,ib⟩ := yf.2.2 i iw
  obtain ⟨_,x,a,ix,ia,ba⟩ := (read i b).mp ib
  obtain rfl := (fn0_function_l K ff).1.2 _ _ _ iy ix
  obtain rfl := yf.1.2 _ _ _ ib ia
  exact KP.mem_irrefl_d K _ ba.predecessor_mem

include real ad dc in
set_option maxHeartbeats 1600000 in
theorem gh_no_real_list (ord : M.IsOrdinal η)
    (single : ∀ i x y, Rd_entry_d i x F → Rd_entry_d i y F → x = y) :
    ∃ x, M.mem x R ∧ ¬ ∃ i, M.mem i η ∧ Rd_entry_d i x F := by
  apply Classical.byContradiction
  intro no
  obtain ⟨D,U,_,_,pow,ultra,cc,fine,A,au,small⟩ := gh_martin_od Z real ad dc
  obtainₛ W,un := ⟪A ∪ η⟫
  obtainₛ L,_rel,read := ⟪S,i ∈ W | ∃ x ∈ R, x ∉ S ∧ rd_entry0_sat_l(i,x,F)⟫ using J
  have total S (sa : M.mem S A) : ∃ i, M.mem i η ∧ Rd_entry_d S i L := by
    obtain ⟨g,gf,onto⟩ := (small S sa).2
    obtain ⟨x,xr,miss⟩ := gh_avoid_sample Z real ((pow S).mp (ultra.1.1 A au S sa)) gf onto
    have hit : ∃ i, M.mem i η ∧ Rd_entry_d i x F :=
      Classical.byContradiction fun h => no ⟨x,xr,h⟩
    obtain ⟨i,ie,ix⟩ := hit
    exact ⟨i,ie,(read S i).mpr ⟨(un S).mpr (.inl sa),(un i).mpr (.inr ie),x,xr,miss,ix⟩⟩
  obtain ⟨S,sa⟩ := ultra.2.1 A au
  obtain ⟨i,ie,_⟩ := total S sa
  obtain ⟨p,pf,pick⟩ := gh_play_choice Z ord ⟨i,ie⟩ A total
  obtainₛ V,both := ⟪A ∪ R⟫
  obtainₛ G,_rel',atG := ⟪S,x ∈ V | x ∈ R ∧ x ∉ S ∧
    ∃ i, rd_entry0_sat_l(S,i,p) ∧ rd_entry0_sat_l(i,x,F)⟫ using J
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M := M) w w := ⟨id,fn0_of_function_l K inj.1,inj.2⟩
  have seq S (sa : M.mem S A) : ∃ x, Rd_entry_d S x G ∧ Fn0_d w w x := by
    obtain ⟨j,_,sj⟩ := pf.2.1 S sa
    obtain ⟨_,_,x,xr,miss,jx⟩ := (read S j).mp (pick S sa j sj)
    exact ⟨x,(atG S x).mpr ⟨(both S).mpr (.inl sa),(both x).mpr (.inr xr),xr,miss,j,sj,jx⟩,
      fn0_of_function_l K ((real.2 x).mp xr)⟩
  obtain ⟨B,x,bu,_,hit⟩ := gh_stable_sequence Z real.1 dc ultra cc au pool seq (by
    intro S x y sx sy
    obtain ⟨_,_,_,_,i,si,ix⟩ := (atG S x).mp sx
    obtain ⟨_,_,_,_,j,sj,jy⟩ := (atG S y).mp sy
    obtain rfl := (fn0_function_l K pf).1.2 _ _ _ si sj
    exact single i x y ix jy)
  obtain ⟨T,tb⟩ := ultra.2.1 B bu
  obtain ⟨C,cu,inside⟩ := fine x ((atG T x).mp (hit T tb)).2.2.1
  obtain ⟨E,eu,eb,ec⟩ := ultra.1.2.2.2 B C bu cu
  obtain ⟨t,te⟩ := ultra.2.1 E eu
  exact ((atG t x).mp (hit t (eb t te))).2.2.2.1 (inside t (ec t te))

#print axioms gh_avoid_sample
#print axioms gh_no_real_list
end UltimateL.Intro.RankMarker
