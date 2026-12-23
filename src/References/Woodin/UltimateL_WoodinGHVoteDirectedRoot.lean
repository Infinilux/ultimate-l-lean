import UltimateL_WoodinGHVotePredClosed
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Retaining all positive source edges on C suffices for exact agreement
on C when the slice is a subset of the source. In that case there can
be no new predecessor and well-foundedness itself is monotone. -/
theorem gh_collapse_of_mono_slice {w R f g E Y P T F C stage : M.Domain}
    (source : Wc_map_d R P T F)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (cr : M.MemberSubset C R)
    (closed : ∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b P → M.mem a C)
    (retained : ∀ a b, M.mem a C → M.mem b C → Rd_entry_d a b P →
      ∃ c, GhCodePair w f g a b c ∧ M.mem c stage)
    (sv : M.MemberSubset stage Y) (ye : M.MemberSubset Y E) :
    ∃ Q V H, Wc_map_d R Q V H ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      (∀ a x, M.mem a C → (Rd_entry_d a x F ↔ Rd_entry_d a x H)) := by
  obtain ⟨Q,_,qr⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := Y)
  have qp a b (ab : Rd_entry_d a b Q) : Rd_entry_d a b P := by
    obtain ⟨ar,br,c,pair,cy⟩ := (qr a b).mp ab
    exact (read a b).mpr ⟨ar,br,c,pair,ye c cy⟩
  have wf : Wf_rel_d R Q := by
    intro B bs bn
    obtain ⟨b,bb,min⟩ := source.well_founded_l (ZF.modelsKP Z) B bs bn
    exact ⟨b,bb,fun a ab aq => min a ab (qp a b aq)⟩
  obtain ⟨V,H,collapse⟩ := wc_map_exists_l Z wf
  have agree a b (ac : M.mem a C) (bc : M.mem b C) :
      Rd_entry_d a b P ↔ Rd_entry_d a b Q := by
    refine ⟨?_,qp a b⟩
    intro ab
    obtain ⟨c,pair,cs⟩ := retained a b ac bc ab
    exact (qr a b).mpr ⟨cr a ac,cr b bc,c,pair,sv c cs⟩
  have cmp a x y (ac : M.mem a C) (ax : Rd_entry_d a x F) (ay : Rd_entry_d a y H) : x = y :=
    gh_collapse_on_predclosed_names Z source collapse cr agree closed
      (fun u v ur vc uv => closed u v ur vc (qp u v uv)) a x y ac ax ay
  refine ⟨Q,V,H,collapse,qr,?_⟩
  intro a x ac
  constructor
  · intro ax
    obtain ⟨y,_,ay⟩ := collapse.function.2.1 a (cr a ac)
    exact (cmp a x y ac ax ay).symm ▸ ay
  · intro ax
    obtain ⟨y,_,ay⟩ := source.function.2.1 a (cr a ac)
    exact (cmp a y x ac ay ax) ▸ ay

/-- An actual stage bound on the positive edges of protected names works
on a large family of directed slices. The arriving seed is literal:
its presence in the transitive collapse already covers all actual reals. -/
theorem gh_seed_root_of_mono_vote {w R f g E P T F C stage x A S a b G h U : M.Domain}
    (source : Wc_map_d R P T F)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (cr : M.MemberSubset C R)
    (closed : ∀ a b, M.mem a R → M.mem b C → Rd_entry_d a b P → M.mem a C)
    (retained : ∀ a b, M.mem a C → M.mem b C → Rd_entry_d a b P →
      ∃ c, GhCodePair w f g a b c ∧ M.mem c stage)
    (seed : Seed (M := M) A R S) (ac : M.mem a C) (ax : Rd_entry_d a x F)
    (bc : M.mem b C) (bs : Rd_entry_d b S F)
    (tails : GhSliceLarge (M := M) U R G h (fun Y =>
      M.MemberSubset stage Y ∧ M.MemberSubset Y E)) :
    GhSliceLarge (M := M) U R G h (fun Y => ∃ Q V H, Wc_map_d R Q V H ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      Rd_entry_d a x H ∧ Rd_entry_d b S H ∧ M.mem R V ∧ M.MemberSubset R V) := by
  apply gh_slice_mono tails
  intro Y good
  obtain ⟨Q,V,H,wf,qr,hold⟩ := gh_collapse_of_mono_slice Z source read cr closed retained good.1 good.2
  have ax' := (hold a x ac).mp ax
  have bs' := (hold b S bc).mp bs
  have st := (wf.function.bound_l bs').2
  obtain ⟨p,pr,tc⟩ := seed
  have rv := wf.transitive S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  exact ⟨Q,V,H,wf,qr,ax',bs',rv,wf.transitive R rv⟩

#print axioms gh_collapse_of_mono_slice
#print axioms gh_seed_root_of_mono_vote
end UltimateL.Intro.RankMarker
