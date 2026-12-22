import UltimateL_WoodinGHTestReflection

/-! Reflecting ranks can be arranged arbitrarily high below Θ.
The preliminary norm labels every ordinal through the requested
bound and ω. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

include real in
theorem gh_seed_norm (th : Theta J R θ) {ν} (vt : M.mem ν θ) :
    ∃ μ f, M.IsOrdinal μ ∧ (ω = μ ∨ M.mem ω μ) ∧ (ν = μ ∨ M.mem ν μ) ∧
      M.IsSetFunctionFromTo J f R μ ∧ M.IsSetSurjectiveOnto J f R μ := by
  obtain ⟨d,_,dw⟩ := real.1.1.1
  have ow := real.1.isOrdinal K
  by_cases wv : M.mem ω ν
  · have hit : ∃ f, M.IsSetFunctionFromTo J f R ν ∧ M.IsSetSurjectiveOnto J f R ν :=
      Classical.byContradiction fun no => th.2.2 ν vt ⟨⟨ω,wv⟩,no⟩
    obtain ⟨f,h⟩ := hit
    exact ⟨ν,f,th.1.mem vt,.inr wv,.inl rfl,h⟩
  have vw : ν = ω ∨ M.mem ν ω := by
    rcases KP.ordinal_trichotomy_l K (th.1.mem vt) ow with e|h|h
    · exact .inl e
    · exact .inr h
    · exact (wv h).elim
  obtainₛ (point) f,ff,read := ⟪r ∈ R ↦ n ∈ ω | rd_entry0_sat_l(d,n,r)⟫ using J
  case value =>
    intro r rr
    have rf := (real.2 r).mp rr
    obtain ⟨n,nw,dn⟩ := rf.2.2 d dw
    exact ⟨n,nw,dn,fun m dm => rf.1.2 d n m dn dm⟩
  refine ⟨ω,f,ow,.inl rfl,vw,ff,fun n nw => ?_⟩
  obtain ⟨r,fr,law⟩ := ZF.exists_constantFunction Z J (source := ω) nw
  have rr := (real.2 r).mpr fr
  exact ⟨r,rr,(read r n).mpr ⟨rr,(law d n).mpr ⟨dw,rfl⟩⟩⟩

include real tags in
theorem gh_seed_extended {μ f} (ff : M.IsSetFunctionFromTo J f R μ)
    (onto : M.IsSetSurjectiveOnto J f R μ) :
    ∃ F, (∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j) ∧
      ∀ i, i = μ ∨ M.mem i μ → ∃ x, M.mem x R ∧ Rd_entry_d x i F := by
  obtainₛ Y,y := ⟪{μ}⟫
  obtainₛ X,x := ⟪μ ∪ Y⟫
  obtainₛ W,w := ⟪R ∪ X⟫
  obtainₛ F,_fr,read := ⟪p,i ∈ W | ∃ r ∈ R, (GhSplit(ω,p,a,r) ∧ rd_entry0_sat_l(r,i,f)) ∨
    (GhSplit(ω,p,b,r) ∧ GhEqual(i,μ))⟫ using J
  refine ⟨F,?_,?_⟩
  · intro p i j pi pj
    obtain ⟨_,_,_,_,hi⟩ := (read p i).mp pi
    obtain ⟨_,_,_,_,hj⟩ := (read p j).mp pj
    rcases hi with ⟨m,ri⟩|⟨m,e⟩ <;> rcases hj with ⟨n,rj⟩|⟨n,g⟩
    · obtain rfl := (gh_split_eq Z real.1 m n).2
      exact ff.1.2 _ _ _ ri rj
    · exact (tags.ab (gh_split_eq Z real.1 m n).1).elim
    · exact (tags.ab (gh_split_eq Z real.1 n m).1).elim
    · exact Eq.trans e (Eq.symm g)
  · rintro i (rfl|im)
    · obtain ⟨p,pr,m⟩ := gh_split_pair Z real tags.br tags.ar
      exact ⟨p,pr,(read p i).mpr ⟨(w p).mpr (.inl pr),(w i).mpr
        (.inr ((x i).mpr (.inr ((y i).mpr rfl)))),a,tags.ar,.inr ⟨m,rfl⟩⟩⟩
    · obtain ⟨r,rr,ri⟩ := onto i im
      obtain ⟨p,pr,m⟩ := gh_split_pair Z real tags.ar rr
      exact ⟨p,pr,(read p i).mpr ⟨(w p).mpr (.inl pr),(w i).mpr
        (.inr ((x i).mpr (.inl im))),r,rr,.inl ⟨m,ri⟩⟩⟩

structure GhRanks (R κ H : M.Domain) : Prop where
  unique : ∀ x i j, GhAtStage (M := M) H x i → GhAtStage (M := M) H x j → i = j
  onto : ∀ i, M.mem i κ → ∃ x, M.mem x R ∧ GhAtStage (M := M) H x i

include real in
theorem gh_reflecting_ranks (th : Theta J R θ) {ν} (vt : M.mem ν θ) (T : M.Domain) :
    ∃ κ H, M.mem ν κ ∧ M.mem ω κ ∧ M.mem κ θ ∧ M.IsLimitOrdinal κ ∧
      GhRanks (M := M) R κ H ∧ GhReflect (M := M) R H κ T := by
  obtain ⟨μ,f,om,wm,vm,ff,onto⟩ := gh_seed_norm Z real th vt
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨F,fn,surj⟩ := gh_seed_extended Z real tags ff onto
  obtain ⟨H,seq⟩ := gh_rank_recursion Z ω R F a b t T th.1
  obtain ⟨κ,kt,gap⟩ := gh_first_gap Z seq th
  have ok := th.1.mem kt
  have mk : M.mem μ κ := by
    apply Classical.byContradiction
    intro no
    have low : κ = μ ∨ M.mem κ μ := by
      rcases KP.ordinal_trichotomy_l K ok om with e|h|h
      · exact .inl e
      · exact .inr h
      · exact (no h).elim
    obtain ⟨x,xr,xk⟩ := surj κ low
    exact gh_gap_misses_base Z real tags seq kt gap fn xr xk
  have up x (h : x = μ ∨ M.mem x μ) : M.mem x κ :=
    h.elim (fun e => e.symm ▸ mk) (ok.transitive μ mk x)
  exact ⟨κ,H,up ν vm,up ω wm,kt,⟨ok,⟨μ,mk⟩,gh_gap_larger Z real tags seq kt gap⟩,
    ⟨fun _ _ _ => gh_label_stage_unique Z seq,gap.2⟩,gh_gap_reflect Z real tags seq kt gap⟩

#print axioms gh_seed_norm
#print axioms gh_seed_extended
#print axioms gh_reflecting_ranks
end UltimateL.Intro.RankMarker
