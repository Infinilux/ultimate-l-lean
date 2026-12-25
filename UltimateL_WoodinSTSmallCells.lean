import UltimateL_WoodinSTSmallRows

/-! Singular δ: one fixed short row supplies distinct tags. For each
i < δ, use the i-th cell in a short row extending past i, tagged with
the index of this row in a cofinal family. Only ordinal choice is used.
Every cell has **two** specific small diagrams, never a union over
a family of diagrams with unbounded sizes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R δ κ μ c P V S A f W : M.Domain}

theorem gh_st_spot_unique {i j x : M.Domain} (ok : M.IsOrdinal κ)
    (ik : M.mem i κ) (jk : M.mem j κ)
    (h : GhSTSpot Z c x i) (s : GhSTSpot Z c x j) : i=j := by
  obtain ⟨ρ,H,L,B,Q,pack,h⟩ := h
  obtain ⟨_,_,_,_,_,pack',s⟩ := s
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z pack pack'
  rcases ok.compare_eq_l Z.1 ik jk with eq|ij|ji
  · exact eq
  · exact (s.2 i ij h.1).elim
  exact (h.2 j ji s.1).elim

structure GhSTCellTable (R δ S μ c P V : M.Domain) : Prop where
  tagWidth : M.mem μ δ
  tag : GhSTSmallRow Z δ S μ c
  tagHits : ∀ i, M.mem i μ → ∃ a, M.mem a R ∧ GhSTSpot Z c a i
  index : M.IsSetFunctionFromTo J P δ μ
  bodies : M.IsSetFunction J V
  present : ∀ i, M.mem i δ → ∃ d, Rd_entry_d i d V ∧
    (∃ κ, M.mem κ δ ∧ M.mem i κ ∧ GhSTSmallRow Z δ S κ d) ∧
    ∃ b, M.mem b R ∧ GhSTSpot Z d b i
  agree : ∀ α i j d e b, Rd_entry_d i α P → Rd_entry_d j α P →
    Rd_entry_d i d V → Rd_entry_d j e V → M.mem b R → GhSTSpot Z d b i → GhSTSpot Z e b j → i=j

set_predicate GhSTTaggedSpot / ghSTTaggedSpot_m (w R c P V x i) in M using Z, Z.1, J :=
  ⟪∃ α d, rd_entry0_sat_l(i,α,P) ∧ rd_entry0_sat_l(i,d,V) ∧
    ∃ a ∈ R, ∃ b ∈ R, GhSplit(w,x,a,b) ∧ GhSTSpot(c,a,α) ∧ GhSTSpot(d,b,i)⟫

theorem gh_st_tagged_cells (real : Baire_d J w R) (od : M.IsOrdinal δ)
    (table : GhSTCellTable Z R δ S μ c P V) :
    ∃ W, GhSTCells (M:=M) R δ W ∧ ∀ i x, Rd_entry_d i x W ↔
      M.mem i δ ∧ M.mem x R ∧ GhSTTaggedSpot Z w R c P V x i := by
  obtainₛ U,un := ⟪δ ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,x ∈ U | i ∈ δ ∧ x ∈ R ∧ GhSTTaggedSpot(w,R,c,P,V,x,i)⟫ using J
  have law i x : Rd_entry_d i x W ↔ M.mem i δ ∧ M.mem x R ∧ GhSTTaggedSpot Z w R c P V x i :=
    ⟨fun ix => ((read i x).mp ix).2.2,
      fun h => (read i x).mpr ⟨(un i).mpr (.inl h.1),(un x).mpr (.inr h.2.1),h⟩⟩
  refine ⟨W,⟨?_,?_⟩,law⟩
  · intro i hi
    obtain ⟨α,am,ia⟩ := table.index.2.2 i hi
    obtain ⟨a,ar,tag⟩ := table.tagHits α am
    obtain ⟨d,id',_,b,br,hit⟩ := table.present i hi
    obtain ⟨x,xr,sp⟩ := gh_split_pair Z real ar br
    exact ⟨x,xr,(law i x).mpr ⟨hi,xr,α,d,ia,id',a,ar,b,br,sp,tag,hit⟩⟩
  intro x _ i _ j _ ix jx
  obtain ⟨_,_,α,d,ia,id',_,_,b,br,sp,ta,hit⟩ := (law i x).mp ix
  obtain ⟨_,_,β,e,jb,je,_,_,_,_,sp',tb,hit'⟩ := (law j x).mp jx
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
  obtain rfl := gh_st_spot_unique Z (od.mem table.tagWidth)
    (table.index.output_mem_of_pairMember ia) (table.index.output_mem_of_pairMember jb) ta tb
  exact table.agree α i j d e b ia jb id' je br hit hit'

set_option maxHeartbeats 1900000 in
theorem gh_st_singular_table (od : M.IsOrdinal δ) (rows : GhSTLowerRows Z R δ S A)
    (md : M.mem μ δ) (seq : M.IsSetFunctionFromTo J f μ δ)
    (cof : ∀ i, M.mem i δ → ∃ α κ, Rd_entry_d α κ f ∧ M.mem i κ) :
    ∃ c P V, GhSTCellTable Z R δ S μ c P V := by
  obtain ⟨z,_,zv,_⟩ := cof μ md
  have nz := seq.input_mem_of_pairMember zv
  obtain ⟨c,_,tag,fresh⟩ := rows.2 μ md ⟨z,nz⟩
  obtainₛ L,_rel,read := ⟪i,a ∈ δ | ∃ κ, rd_entry0_sat_l(a,κ,f) ∧ i ∈ κ⟫ using J
  have cover i (hi : M.mem i δ) : ∃ a, M.mem a μ ∧ Rd_entry_d i a L := by
    obtain ⟨a,κ,ak,ik⟩ := cof i hi
    have am := seq.input_mem_of_pairMember ak
    exact ⟨a,am,(read i a).mpr ⟨hi,od.transitive _ md a am,κ,ak,ik⟩⟩
  obtain ⟨P,pf,pick⟩ := gh_play_choice Z (od.mem md) ⟨z,nz⟩ δ cover
  have pf' := fn0_function_l K pf
  obtainₛ _D,_ran,V,vf,law := ⟪i ∈ δ ↦ d |
    ∃ α κ, rd_entry0_sat_l(i,α,P) ∧ rd_entry0_sat_l(α,κ,f) ∧ rd_entry0_sat_l(κ,d,A)⟫ using J
  case total =>
    intro i hi
    obtain ⟨a,_,ia⟩ := pf.2.1 i hi
    obtain ⟨_,_,κ,ak,ik⟩ := (read i a).mp (pick i hi a ia)
    obtain ⟨d,kd,_⟩ := rows.2 κ (seq.output_mem_of_pairMember ak) ⟨i,ik⟩
    exact ⟨d,a,κ,ia,ak,kd⟩
  case unique =>
    rintro i _ d e ⟨a,k,ia,ak,kd⟩ ⟨b,l,ib,bl,le⟩
    obtain rfl := pf'.1.2 i a b ia ib
    obtain rfl := seq.1.2 a k l ak bl
    exact rows.1.2 _ _ _ kd le
  refine ⟨c,P,V,md,tag,fresh,pf',vf.1,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,ia⟩ := pf.2.1 i hi
    obtain ⟨_,_,κ,ak,ik⟩ := (read i a).mp (pick i hi a ia)
    have small := seq.output_mem_of_pairMember ak
    obtain ⟨d,kd,short,hit⟩ := rows.2 κ small ⟨i,ik⟩
    exact ⟨d,(law i d).mpr ⟨hi,a,κ,ia,ak,kd⟩,⟨κ,small,ik,short⟩,hit i ik⟩
  intro a i j d e b ia ja id' je _ hi hj
  obtain ⟨_,u,k,iu,uk,kd⟩ := (law i d).mp id'
  obtain ⟨_,v,l,jv,vl,le⟩ := (law j e).mp je
  obtain rfl := pf'.1.2 i a u ia iu
  obtain rfl := pf'.1.2 j a v ja jv
  obtain rfl := seq.1.2 a k l uk vl
  obtain rfl := rows.1.2 k d e kd le
  exact gh_st_spot_unique Z od (pf.bound_l ia).1 (pf.bound_l ja).1 hi hj

theorem gh_st_cofinal_table (od : M.IsOrdinal δ) (rows : GhSTLowerRows Z R δ S A)
    (md : M.mem μ δ) (cof : M.HasCofinalOrdinalSequence J μ δ) :
    ∃ c P V, GhSTCellTable Z R δ S μ c P V := by
  obtain ⟨f,cf⟩ := cof
  apply gh_st_singular_table Z od rows md cf.isSetFunctionFromTo
  intro i hi
  obtain ⟨D,rng,s⟩ := cf.2.2.1.2.2
  obtain ⟨a,ar,ia⟩ := (s i).mp hi
  obtain ⟨n,na⟩ := (rng a).mp ar
  exact ⟨n,a,na,ia⟩

#print axioms gh_st_tagged_cells
#print axioms gh_st_singular_table
#print axioms gh_st_cofinal_table
end UltimateL.Intro.RankMarker
