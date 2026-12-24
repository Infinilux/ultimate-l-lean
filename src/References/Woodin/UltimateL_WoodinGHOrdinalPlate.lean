import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHOrdinalPrefix
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

/- At each index compute a prefix of the true quotient graph in a
larger rud-closed layer. Only smaller certified prefixes, the real
carrier, the order and the ordinal are used as data. -/
set_predicate GhOrdinalCell / ghOrdinalCell_m (R W D a p) in M :=
  ⟪∃ j ∈ a, ∃ x ∈ R, kpair0_sat_l(p,x,j) ∧
    ∃ G ∈ D, GhOrdinalRows(R,W,G,j) ∧ GhOrdinalRow(R,W,G,x,j)⟫

theorem gh_ordinal_cell_delta {n} (R W D a p : Term n) :
    (ghOrdinalCell_m R W D a p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (gh_ordinal_rows_delta ..) (gh_ordinal_row_delta ..)))))

variable (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y))

include fn onto cmp ord in
set_option maxHeartbeats 1100000 in
theorem gh_ordinal_prefix_step (oa : M.IsOrdinal a) (sub : M.MemberSubset a η)
    (dc : M.mem D C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (td : M.TransitiveSet D) (rd : Rd_closed_d D)
    (rD : M.mem R D) (wD : M.mem W D) (aD : M.mem a D)
    (prev : ∀ j, M.mem j a → ∃ G, M.mem G D ∧ GhPrefixReads (M:=M) R F G j) :
    ∃ G, M.mem G C ∧ GhPrefixReads (M:=M) R F G a := by
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ ghOrdinalCell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ gh_ordinal_cell_delta .. }
  let ρ : Env M 4 := ⟨fun i => [R,W,D,a].get i,fun _ => a⟩
  have params : ∀ i, M.mem (ρ.bound i) C ∧ M.MemberSubset (ρ.bound i) D :=
    Fin.cases ⟨tc D dc R rD,td R rD⟩
      (Fin.cases ⟨tc D dc W wD,td W wD⟩ (Fin.cases ⟨dc,fun _ => id⟩
        (Fin.cases ⟨tc D dc a aD,td a aD⟩ (fun i => i.elim0))))
  obtain ⟨G,gc,cut⟩ := rd_bounded_filter_l K rc tc dc td φ ρ params
  have law p : M.mem p G ↔ M.mem p D ∧ GhOrdinalCell (M:=M) R W D a p := by
    rw [cut]
    simp only [φ,schema_eval,ghOrdinalCell_sat_l Z.1]
    rfl
  refine ⟨G,gc,fun j ja x xr => ?_⟩
  have oj := oa.mem ja
  have jη := sub j ja
  have sj := ord.transitive j jη
  constructor
  · rintro ⟨p,pair,pg⟩
    obtain ⟨_,u,_,y,_,pair',H,_,rows,row⟩ := (law p).mp pg
    obtain ⟨rfl,rfl⟩ := J.injective pair pair'
    exact (gh_ordinal_row_iff Z ord fn onto cmp jη xr
      ((gh_ordinal_history_iff Z ord fn onto cmp oj sj).mp rows)).mp row
  intro xj
  obtain ⟨H,hd,read⟩ := prev j ja
  obtain ⟨p,pair⟩ := J.total x j
  have xd := td R rD x xr
  have pd := rd .opair x j x xd (td a aD j ja) xd p (rd_opair_value_l Z.1 pair)
  exact ⟨p,pair,(law p).mpr ⟨pd,j,ja,x,xr,pair,H,hd,
    (gh_ordinal_history_iff Z ord fn onto cmp oj sj).mpr read,
    (gh_ordinal_row_iff Z ord fn onto cmp jη xr read).mpr xj⟩⟩

set_predicate GhOrdinalPlate / ghOrdinalPlate_m (S Q R F i) in M using K,Z.1 :=
  ⟪∃ h c C, GhNestedHeight(Q,i,h) ∧ KP.succ0_sat_l(c,h) ∧
    Relative.ja_value_sat_l(S,c,C) ∧ ∃ G ∈ C, GhPrefixReads(R,F,G,i)⟫

include Z in
theorem gh_ordinal_plate_below (tq : M.TransitiveSet Q) (oa : M.IsOrdinal a)
    (ja : M.mem j a) (height : GhNestedHeight (M:=M) Q a h)
    (jd : Relative.Ja_value_d S h D) (old : GhOrdinalPlate (M:=M) S Q R F j) :
    ∃ G, M.mem G D ∧ GhPrefixReads (M:=M) R F G j := by
  obtain ⟨l,c,C,hl,cl,jc,G,gc,read⟩ := old
  have lim := (gh_nested_height_lim Z tq oa height).1
  have lh := gh_nested_height_strict Z tq oa ja hl height
  have ch := Pmax.Prep.succ_mem_limit_l Z lim lh cl
  exact ⟨G,ja_mono_l S P₀ (lim.1.transitive c ch) jc jd G gc,read⟩

#print axioms gh_ordinal_prefix_step
#print axioms gh_ordinal_plate_below
end UltimateL.Intro.RankMarker
