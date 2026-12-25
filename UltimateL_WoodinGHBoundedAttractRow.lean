import UltimateL_WoodinGHSlidingUnbounded

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {l c η V : M.Domain}

/-- Challenge y may be met by any legitimate successor z at an earlier
stage. Only first entry is recorded. No strategy or ordinal map is a
parameter of this arithmetic operation. -/
set_predicate GhAttractRow / ghAttractRow_m (R W V G x j) in M :=
  ⟪(∀ i ∈ j, ¬ rd_entry0_sat_l(x,i,G)) ∧
    ∀ y ∈ R, rd_entry0_sat_l(y,x,W) → ∃ z ∈ R, rd_entry0_sat_l(z,y,V) ∧
      ∃ k ∈ j, rd_entry0_sat_l(z,k,G)⟫

set_predicate GhAttractRows / ghAttractRows_m (R W V G a) in M :=
  ⟪∀ j ∈ a, ∀ x ∈ R, rd_entry0_sat_l(x,j,G) ↔ GhAttractRow(R,W,V,G,x,j)⟫

set_predicate GhAttractCell / ghAttractCell_m (R W V D a p) in M :=
  ⟪∃ j ∈ a, ∃ x ∈ R, kpair0_sat_l(p,x,j) ∧
    ∃ G ∈ D, GhAttractRows(R,W,V,G,j) ∧ GhAttractRow(R,W,V,G,x,j)⟫

theorem gh_attract_row_delta {n} (R W V G x j : Term n) :
    (ghAttractRow_m R W V G x j).IsDelta0 :=
  .conj (.forallMem _ (.neg (rd_entry0_delta_l ..)))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj
      (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))))

theorem gh_attract_rows_delta {n} (R W V G a : Term n) :
    (ghAttractRows_m R W V G a).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (gh_attract_row_delta ..)))

theorem gh_attract_cell_delta {n} (R W V D a p : Term n) :
    (ghAttractCell_m R W V D a p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (gh_attract_rows_delta ..) (gh_attract_row_delta ..)))))

theorem gh_attract_row_mono (xr : M.mem x R) (prev : GhPrefixReads (M:=M) R F G j)
    (row : GhAttractRow (M:=M) R W V F x j) :
    GhAttractRow (M:=M) R W V G x j := by
  refine ⟨fun i ij xi => row.1 i ij ((prev i ij x xr).mp xi),fun y yr yx => ?_⟩
  obtain ⟨z,zr,zy,k,kj,zk⟩ := row.2 y yr yx
  exact ⟨z,zr,zy,k,kj,(prev k kj z zr).mpr zk⟩

theorem gh_attract_row_eq (xr : M.mem x R) (prev : GhPrefixReads (M:=M) R F G j) :
    GhAttractRow (M:=M) R W V G x j ↔ GhAttractRow (M:=M) R W V F x j :=
  ⟨gh_attract_row_mono xr (F:=G) (G:=F) (fun i ij y yr => (prev i ij y yr).symm),
    gh_attract_row_mono xr prev⟩

include Z in
theorem gh_attract_agree (oa : M.IsOrdinal a)
    (left : GhAttractRows (M:=M) R W V G a) (right : GhAttractRows (M:=M) R W V F a) :
    GhPrefixReads (M:=M) R F G a := by
  obtainₛ D,cut := ⟪j ∈ a | ¬ (∀ x ∈ R, rd_entry0_sat_l(x,j,G) ↔ rd_entry0_sat_l(x,j,F))⟫
  intro j ja
  apply Classical.byContradiction
  intro miss
  obtain ⟨i,id',first⟩ := KP.mem_minimal_exists_d K ⟨j,(cut j).mpr ⟨ja,miss⟩⟩
  obtain ⟨ia,bad⟩ := (cut i).mp id'
  apply bad
  have old : GhPrefixReads (M:=M) R F G i := fun k ki =>
    Classical.byContradiction fun h => first k ((cut k).mpr ⟨oa.transitive i ia k ki,h⟩) ki
  intro x xr
  exact (left i ia x xr).trans ((gh_attract_row_eq xr old).trans (right i ia x xr).symm)

include Z in
set_option maxHeartbeats 1200000 in
theorem gh_attract_prefix_step (oa : M.IsOrdinal a)
    (dc : M.mem D C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (td : M.TransitiveSet D) (rd : Rd_closed_d D)
    (rD : M.mem R D) (wD : M.mem W D) (vD : M.mem V D) (aD : M.mem a D)
    (prev : ∀ j, M.mem j a → ∃ G, M.mem G D ∧ GhAttractRows (M:=M) R W V G j) :
    ∃ G, M.mem G C ∧ GhAttractRows (M:=M) R W V G a := by
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghAttractCell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ gh_attract_cell_delta .. }
  let ρ : Env M 5 := ⟨fun i => [R,W,V,D,a].get i,fun _ => a⟩
  have params : ∀ i, M.mem (ρ.bound i) C ∧ M.MemberSubset (ρ.bound i) D :=
    Fin.cases ⟨tc D dc R rD,td R rD⟩
      (Fin.cases ⟨tc D dc W wD,td W wD⟩ (Fin.cases ⟨tc D dc V vD,td V vD⟩
        (Fin.cases ⟨dc,fun _ => id⟩ (Fin.cases ⟨tc D dc a aD,td a aD⟩ (fun i => i.elim0)))))
  obtain ⟨G,gc,cut⟩ := rd_bounded_filter_l K rc tc dc td φ ρ params
  have law p : M.mem p G ↔ M.mem p D ∧ GhAttractCell (M:=M) R W V D a p := by
    rw [cut]
    simp only [φ,schema_eval,ghAttractCell_sat_l Z.1]
    rfl
  have agrees j (ja : M.mem j a) H (rows : GhAttractRows (M:=M) R W V H j) :
      GhPrefixReads (M:=M) R H G j := by
    intro i ij x xr
    have oi := (oa.mem ja).mem ij
    have small : GhAttractRows (M:=M) R W V H i :=
      fun k ki => rows k ((oa.mem ja).transitive i ij k ki)
    have ia := oa.transitive j ja i ij
    constructor
    · rintro ⟨p,pair,pg⟩
      obtain ⟨_,u,_,y,_,pair',L,_,ll,row⟩ := (law p).mp pg
      obtain ⟨rfl,rfl⟩ := J.injective pair pair'
      exact (rows i ij x xr).mpr ((gh_attract_row_eq xr
        (gh_attract_agree Z oi ll small)).mp row)
    intro xi
    obtain ⟨L,ld,ll⟩ := prev i ia
    obtain ⟨p,pair⟩ := J.total x i
    have xd := td R rD x xr
    have pd := rd .opair x i x xd (td a aD i ia) xd p (rd_opair_value_l Z.1 pair)
    exact ⟨p,pair,(law p).mpr ⟨pd,i,ia,x,xr,pair,L,ld,ll,
      (gh_attract_row_eq xr (gh_attract_agree Z oi ll small)).mpr ((rows i ij x xr).mp xi)⟩⟩
  refine ⟨G,gc,fun j ja x xr => ?_⟩
  constructor
  · rintro ⟨p,pair,pg⟩
    obtain ⟨_,u,_,y,_,pair',H,_,rows,row⟩ := (law p).mp pg
    obtain ⟨rfl,rfl⟩ := J.injective pair pair'
    exact (gh_attract_row_eq xr (agrees j ja H rows)).mpr row
  intro row
  obtain ⟨H,hd,rows⟩ := prev j ja
  obtain ⟨p,pair⟩ := J.total x j
  have xd := td R rD x xr
  have pd := rd .opair x j x xd (td a aD j ja) xd p (rd_opair_value_l Z.1 pair)
  exact ⟨p,pair,(law p).mpr ⟨pd,j,ja,x,xr,pair,H,hd,rows,
    (gh_attract_row_eq xr (agrees j ja H rows)).mp row⟩⟩

#print axioms gh_attract_agree
#print axioms gh_attract_prefix_step
end UltimateL.Intro.RankMarker
