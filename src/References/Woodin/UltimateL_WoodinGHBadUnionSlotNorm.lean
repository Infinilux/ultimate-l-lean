import UltimateL_WoodinGHLimitCutRecover

/-! For limit κ a strict cutoff comparison identifies its own support as
the reals having an outgoing edge. The support rank collapses onto κ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2200000 in
theorem gh_fixed_local_cuts_from_fibers {w R θ κ η F : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (ord : M.IsOrdinal η)
    (rank : M.IsSetFunctionFromTo J F R η) (ok : M.IsOrdinal κ) (below : M.MemberSubset κ η)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (cells : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d x i F)) :
    ∀ i, M.mem i κ → ∃ Y, GhPresented Z w R θ Y ∧ ∀ p, M.mem p R →
    ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y → (M.mem p Y ↔ GhCutLess (M:=M) η F i x y) := by
  intro i ik
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,read := ⟪j,p ∈ V | GhCompareCell(w,R,η,F,j,p)⟫ using J
  have jk j (h : M.mem j i ∨ j = i) : M.mem j κ :=
    h.elim (fun m => ok.transitive i ik j m) (fun e => e.symm ▸ ik)
  have eq j (h : M.mem j i ∨ j = i) p (pr : M.mem p R) :
      Rd_entry_d j p W ↔ GhCompareCell Z w R η F j p :=
    (read j p).trans ((and_iff_right ((un _).mpr (.inl (jk j h)))).trans
      (and_iff_right ((un _).mpr (.inr pr))))
  have each j (h : M.mem j i ∨ j = i) :
      GhPointclass Z w R θ (fun p => Rd_entry_d j p W) :=
    gh_pc_congr Z (gh_pc_compare_cell Z real ad dc th coord spl ord rank ok below small cells (jk j h))
      (fun p pf => (eq j h p ((real.2 _).mpr (fn0_function_l K pf))).symm)
  obtain ⟨Y,yes,rows⟩ := gh_pc_union_through Z real ad dc th (small i ik) each
  refine ⟨Y,yes,?_⟩
  intro p pr x xr y yr pair
  refine (rows p (fn0_of_function_l K ((real.2 p).mp pr))).trans ⟨?_,?_⟩
  · rintro ⟨j,h,jp⟩
    obtain ⟨_,_,_,_,k,xj,d,dt,yd,jd⟩ := (eq j h p pr).mp jp
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 pair k
    refine ⟨j,below j (jk j h),xj,d,dt,yd,jd,fun ij => ?_⟩
    rcases h with ji|rfl
    · exact KP.mem_irrefl_d K i ((ok.mem ik).transitive _ ji i ij)
    exact KP.mem_irrefl_d K _ ij
  · rintro ⟨j,jt,xj,k,kt,yk,lt,notlt⟩
    have h : M.mem j i ∨ j = i := by
      rcases KP.ordinal_trichotomy_l K (ord.mem jt) (ord.mem (below i ik)) with e|ji|ij
      · exact .inr e
      · exact .inl ji
      exact (notlt ij).elim
    exact ⟨j,h,(eq j h p pr).mpr ⟨x,xr,y,yr,pair,xj,k,kt,yk,lt⟩⟩


set_option maxHeartbeats 2300000 in
theorem gh_bad_union_full_slot_norm {w R θ κ W A : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (parts : ∀ i, M.mem i κ → ∀ E, GhIndexCell (M:=M) R W i E → GhPresented Z w R θ E)
    (union : GhIndexUnion (M:=M) R W κ A) (miss : ¬ GhPresented Z w R θ A) :
    ∃ ν F, M.IsOrdinal ν ∧ M.SuccessorOf ν κ ∧ M.IsSetFunctionFromTo J F R ν ∧
    M.IsSetSurjectiveOnto J F R ν ∧ (∀ x, M.mem x A ↔ M.mem x R ∧ ∃ i, M.mem i κ ∧ Rd_entry_d x i F) ∧
    ∀ i, M.mem i κ → ∃ Y, GhPresented Z w R θ Y ∧ ∀ p, M.mem p R →
      ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y → (M.mem p Y ↔ GhCutLess (M:=M) ν F i x y) := by
  obtainₛ S,s := ⟪i ∈ κ | GhUsed(R,W,i)⟫
  obtain ⟨H,bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z J
    (gh_enumerate_used Z ok small parts union miss s) (ZF.exists_inclusionInjection Z J fun i is' => ((s i).mp is').1)
  have inj := bij.1
  obtain ⟨ν,on',succ⟩ := KP.ordinal_successor_l K ok
  obtain ⟨F,ff,read⟩ := gh_slot_function Z ok s inj succ (R:=R)
  have le : M.MemberSubset κ ν := fun j jk => (succ j).mpr (.inl jk)
  have domain x : M.mem x A ↔ M.mem x R ∧ ∃ i, M.mem i κ ∧ Rd_entry_d x i F := by
    constructor
    · intro xa
      obtain ⟨xr,anyHit⟩ := (union _).mp xa
      obtain ⟨j,jk,jx⟩ := gh_first_hit Z ok anyHit
      obtain ⟨i,ik,ij⟩ := bij.2 _ ((s j).mpr ⟨jk,x,xr,jx⟩)
      exact ⟨xr,i,ik,(read x i).mpr ⟨xr,.inl ((gh_slot_iff Z inj ik ij).mpr jx)⟩⟩
    · rintro ⟨xr,i,ik,xi⟩
      rcases ((read x i).mp xi).2 with hit|⟨eq,_⟩
      · obtain ⟨_,j,ij,new⟩ := hit
        exact (union _).mpr ⟨xr,j,((s j).mp (inj.1.output_mem_of_pairMember ij)).1,new.1⟩
      · exact (KP.mem_irrefl_d K κ (eq ▸ ik)).elim
  have cover i (it : M.mem i ν) : ∃ x, M.mem x R ∧ Rd_entry_d x i F := by
    rcases (succ i).mp it with ik|eq
    · obtain ⟨j,js,ij⟩ := inj.1.2.2 i ik
      obtain ⟨_,x,xr,hit⟩ := (s j).mp js
      exact ⟨x,xr,(read x i).mpr ⟨xr,.inl ⟨ik,j,ij,hit⟩⟩⟩
    · obtain rfl := Z.1.eq_of_same_members _ _ eq
      obtain ⟨x,xr,no⟩ := gh_absent_real Z real ad dc th union miss
      obtain ⟨j,jv,xj⟩ := ff.2.2 _ xr
      rcases (succ j).mp jv with jk|eq'
      · exact (no ((domain x).mpr ⟨xr,j,jk,xj⟩)).elim
      · obtain rfl := Z.1.eq_of_same_members _ _ eq'
        exact ⟨x,xr,xj⟩
  refine ⟨ν,F,on',succ,ff,cover,domain,gh_fixed_local_cuts_from_fibers Z real ad dc th on' ff ok le small ?_⟩
  intro i ik
  obtain ⟨j,js,ij⟩ := inj.1.2.2 i ik
  have pc := gh_pc_first_cell Z real ad dc th ok small parts ((s j).mp js).1
  apply gh_pc_congr Z pc
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  refine ((gh_slot_iff Z inj ik ij).symm.trans ⟨fun a => (read x i).mpr ⟨xr,.inl a⟩,?_⟩)
  intro xi
  rcases ((read x i).mp xi).2 with h|⟨eq,_⟩
  · exact h
  · exact (KP.mem_irrefl_d K κ (eq ▸ ik)).elim

#print axioms gh_bad_union_full_slot_norm
end UltimateL.Intro.RankMarker
