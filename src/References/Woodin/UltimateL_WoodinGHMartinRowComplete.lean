import UltimateL_WoodinGHMartinBallotMeasure

/-! Recover countable completeness of each individual live row from
joint completeness of one coherent tower through it. Put test j at
stage n+j and use the full carrier at the unused earlier stages. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

set_predicate GhMSSpread / ghMSSpread_m (w P n F i X) in M using J :=
  ⟪∀ r, r ∈ X ↔ Fn0_d(i,P,r) ∧ ∀ j ∈ w, Formula.satisfies_isOrdinalAddition_iff(i,n,j) →
    ∀ D, rd_entry0_sat_l(j,D,F) → ∃ z ∈ D, z ⊆ r⟫

include Z in
private theorem ms_spread_sequence (hw : M.IsOmega w) (P n F : M.Domain) :
    ∃ C A, Fn0_d w C A ∧ ∀ i X, Rd_entry_d i X A → GhMSSpread Z w P n F i X := by
  obtain ⟨I,fs⟩ := ZF.fseq_space_exists_l J Z hw P
  obtainₛ C,cr,A,af,ar := ⟪i ∈ w ↦ X | GhMSSpread(w,P,n,F,i,X)⟫ using J
  case total =>
    intro i iw
    obtainₛ X,read := ⟪r ∈ I | Fn0_d(i,P,r) ∧ ∀ j ∈ w, Formula.satisfies_isOrdinalAddition_iff(i,n,j) →
      ∀ D, rd_entry0_sat_l(j,D,F) → ∃ z ∈ D, z ⊆ r⟫ using J
    refine ⟨X,fun r => (read r).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
    exact (fs r).mpr ⟨i,iw,fn0_function_l K h.1⟩
  case unique =>
    intro i _ X Y a b
    exact Z.1.eq_of_same_members X Y fun r => (a r).trans (b r).symm
  exact ⟨C,A,fn0_of_function_l K af,fun i X ix => ((ar i X).mp ix).2⟩

include Z in
set_option maxHeartbeats 2300000 in
theorem gh_martin_row_complete (hw : M.IsOmega w) (tower : Fn0_d w C N)
    (rows : ∀ i V, Rd_entry_d i V N → ∃ Y, Rq_words_d i P Y ∧ IsFilter_d (ℳ:=M) Y V)
    (coh : Td_coherent_tower_d P N) (joint : GhJointThread (M:=M) w P N)
    (nu : Rd_entry_d n U N) (words : Rq_words_d n P X) : FilterZF.Cc_d w X U := by
  intro F ff
  have ord := hw.isOrdinal K
  have nw := (tower.bound_l nu).1
  obtain ⟨C',A,af,read⟩ := ms_spread_sequence Z hw P n F
  have large : ∀ i S, Rd_entry_d i S A → ∃ V, Rd_entry_d i V N ∧ M.mem S V := by
    intro i S iS
    have iw := (af.bound_l iS).1
    obtain ⟨V,_,iv⟩ := tower.2.1 _ iw
    obtain ⟨Y,ys,filt⟩ := rows _ _ iv
    have atS := read i S iS
    refine ⟨V,iv,?_⟩
    by_cases ex : ∃ j, M.mem j w ∧ M.IsOrdinalAddition J i n j
    · obtain ⟨j,jw,sum⟩ := ex
      have ni : M.MemberSubset n i := by
        rcases ZF.ordinalAddition_left_eq_or_mem Z J (ord.mem jw) sum with eq|lt
        · exact eq ▸ fun _ h => h
        exact (ord.mem iw).transitive.memberSubset lt
      obtain ⟨D,du,jd⟩ := ff.2.1 j jw
      obtain ⟨X₀,Y₀,xs,ys',project⟩ := coh n i U V nu iv ni
      have dx : M.MemberSubset D X₀ := by
        obtain ⟨W,ws,fn⟩ := rows n U nu
        exact fun r rd => (xs r).mpr ((ws r).mp (fn.1 D du r rd))
      obtain ⟨E,er,iff⟩ := project D dx
      refine filt.2.2.1 E S (iff.mp du) ?_ (fun r rs => (ys r).mpr ((atS r).mp rs).1)
      intro r re
      obtain ⟨ry,z,zd,zr⟩ := (er r).mp re
      refine (atS r).mpr ⟨(ys' r).mp ry,?_⟩
      intro k kw add B kb
      obtain rfl := ZF.ordinalAddition_right_injective Z J (ord.mem nw) (ord.mem jw) (ord.mem kw) sum add
      obtain rfl := (fn0_function_l K ff).1.2 _ _ _ jd kb
      exact ⟨z,zd,zr⟩
    exact filt.2.2.1 Y S filt.2.1
      (fun r ry => (atS r).mpr ⟨(ys r).mp ry,fun j jw add => (ex ⟨j,jw,add⟩).elim⟩)
      (fun r rs => (ys r).mpr ((atS r).mp rs).1)
  obtain ⟨b,bf,hit⟩ := joint C' A af large
  have f := fn0_function_l K bf
  obtain ⟨t,tf,rest,_⟩ := ds_prefix_l J Z hw f nw
  refine ⟨t,(words t).mpr (fn0_of_function_l K tf),?_⟩
  intro j D jw jd
  obtain ⟨i,sum,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ord.mem jw)
  have iw := ZF.ordinalAddition_mem_omega Z J hw nw jw sum
  obtain ⟨S,_,iS⟩ := af.2.1 i iw
  obtain ⟨r,rs,_,rb⟩ := hit i S iS
  obtain ⟨z,zd,zr⟩ := ((read i S iS r).mp rs).2 j jw sum D jd
  obtain ⟨W,ws,fn⟩ := rows n U nu
  have zf := fn0_function_l K ((ws z).mp (fn.1 D (ff.bound_l jd).2 z zd))
  have eq := ((ds_restrict_iff_l J zf f.1).mpr (fun p pz => rb p (zr p pz))).eq Z.1 rest
  exact eq ▸ zd

#print axioms gh_martin_row_complete
end UltimateL.Intro.RankMarker
