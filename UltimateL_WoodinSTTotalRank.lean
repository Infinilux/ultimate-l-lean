import UltimateL_WoodinSTProductAlternative

/-! Complete a partial strict norm by sending the complement of the
domain to zero. Its new comparison is a finite Boolean combination
of the old relation and its sections. Neither a uniformizer nor a
witness for each rank is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ ζ z o D F E a b : M.Domain}

include Z in
private theorem zero_or_pos (ord : M.IsOrdinal ζ) (zero : ∀ t, ¬ M.mem t z)
    (lo : M.mem z ζ) {i : M.Domain} (hi : M.mem i ζ) : i=z ∨ M.mem z i := by
  rcases ord.compare_eq_l Z.1 hi lo with eq|lt|gt
  · exact .inl eq
  · exact (zero _ lt).elim
  exact .inr gt

include Z in
theorem gh_st_rank_domain (ord : M.IsOrdinal ζ) (zero : ∀ t, ¬ M.mem t z)
    (lo : M.mem z ζ) (zo : M.mem z o) (hi : M.mem o ζ)
    (fn : M.IsSetFunctionFromTo J F D ζ) (az : Rd_entry_d a z F) (bo : Rd_entry_d b o F) :
    ∀ x, M.mem x D ↔ GhRankLt (M:=M) ζ F a x ∨ GhRankLt (M:=M) ζ F x b := by
  intro x
  constructor
  · intro xd
    obtain ⟨i,iz,xi⟩ := fn.2.2 x xd
    rcases zero_or_pos Z ord zero lo iz with rfl|lt
    · exact .inr ⟨i,lo,xi,o,hi,bo,zo⟩
    exact .inl ⟨z,lo,az,i,iz,xi,lt⟩
  rintro (⟨_,_,_,_,_,xi,_⟩|⟨_,_,xi,_⟩)
  all_goals exact fn.input_mem_of_pairMember xi

set_option maxHeartbeats 1500000 in
theorem gh_st_total_rank (ord : M.IsOrdinal ζ) (zero : ∀ t, ¬ M.mem t z)
    (lo : M.mem z ζ) (az : Rd_entry_d a z F)
    (part : GhSTPartialNorm Z w R D ζ F E) :
    ∃ G, M.IsSetFunctionFromTo J G R ζ ∧ M.IsSetSurjectiveOnto J G R ζ ∧
      ∀ x y, M.mem x R → M.mem y R →
        (GhRankLt (M:=M) ζ G x y ↔ GhRankLt (M:=M) ζ F x y ∨
          (¬ GhRankLt (M:=M) ζ F a x) ∧ GhRankLt (M:=M) ζ F a y) := by
  obtain ⟨sub,fn,onto,_⟩ := part
  obtainₛ (point) G,gf,graph := ⟪x ∈ R ↦ i ∈ ζ |
    rd_entry0_sat_l(x,i,F) ∨ (x ∉ D ∧ i=z)⟫ using J
  case value =>
    intro x _
    by_cases xd : M.mem x D
    · obtain ⟨i,iz,xi⟩ := fn.2.2 x xd
      exact ⟨i,iz,.inl xi,fun j h => fn.1.2 _ _ _ xi (h.resolve_right (fun h => h.1 xd))⟩
    exact ⟨z,lo,.inr ⟨xd,rfl⟩,fun j h =>
      (h.resolve_left (fun xj => xd (fn.input_mem_of_pairMember xj))).2.symm⟩
  have keep {x i} (xi : Rd_entry_d x i F) : Rd_entry_d x i G :=
    (graph x i).mpr ⟨sub x (fn.input_mem_of_pairMember xi),.inl xi⟩
  have have_pos {x i} (xi : Rd_entry_d x i F) (zi : M.mem z i) :
      GhRankLt (M:=M) ζ F a x := ⟨z,lo,az,i,fn.output_mem_of_pairMember xi,xi,zi⟩
  have pos {x} (h : GhRankLt (M:=M) ζ F a x) : ∃ i, Rd_entry_d x i F ∧ M.mem z i := by
    obtain ⟨j,_,aj,i,_,xi,ji⟩ := h
    obtain rfl := fn.1.2 a j z aj az
    exact ⟨i,xi,ji⟩
  refine ⟨G,gf,?_,?_⟩
  · intro i hi
    obtain ⟨x,xd,xi⟩ := onto i hi
    exact ⟨x,sub _ xd,keep xi⟩
  intro x y xr _
  constructor
  · rintro ⟨i,hi,xi,j,hj,yj,ij⟩
    have yF : Rd_entry_d y j F := ((graph y j).mp yj).2.resolve_right
      (fun h => zero i (h.2 ▸ ij))
    rcases ((graph x i).mp xi).2 with xf|⟨xd,eq⟩
    · exact .inl ⟨i,hi,xf,j,hj,yF,ij⟩
    refine .inr ⟨?_,have_pos yF (eq ▸ ij)⟩
    intro p
    obtain ⟨_,xf,_⟩ := pos p
    exact xd (fn.input_mem_of_pairMember xf)
  rintro (⟨i,hi,xi,j,hj,yj,ij⟩|⟨nx,py⟩)
  · exact ⟨i,hi,keep xi,j,hj,keep yj,ij⟩
  obtain ⟨j,yj,zj⟩ := pos py
  obtain ⟨i,hi,xi⟩ := gf.2.2 x xr
  have eq : i=z := by
    rcases ((graph x i).mp xi).2 with xf|h
    · exact (zero_or_pos Z ord zero lo hi).resolve_right (fun zi => nx (have_pos xf zi))
    exact h.2
  exact ⟨i,hi,xi,j,fn.output_mem_of_pairMember yj,keep yj,eq.symm ▸ zj⟩

#print axioms gh_st_rank_domain
#print axioms gh_st_total_rank
end UltimateL.Intro.RankMarker
