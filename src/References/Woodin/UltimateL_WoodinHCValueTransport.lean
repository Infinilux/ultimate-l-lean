import UltimateL_WoodinHCAnchorChart

/-! Equality of transitive values, not equality of raw names,
determines every one-variable pure test on the code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {N : Structure.{u}} {M : Structure.{v}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Transport any pure set-level satisfaction across a full map,
when the carrier is an actual mapped set. This includes the
universal Jensen-value tag, not only bounded formulas. -/
theorem gh_set_level_formula_map (e : FullMap N M)
    {U y : N.Domain} (hy : N.mem y U) (φ : Formula 1 1) :
    let h₀ : Nonempty {x : N.Domain // N.mem x U} := ⟨⟨y,hy⟩⟩
    let h₁ : Nonempty {x : M.Domain // M.mem x (e.map U)} := ⟨⟨e.map y,e.mem.mpr hy⟩⟩
    Formula.satisfies
      (⟨fun _ => ⟨y,hy⟩,fun _ => ⟨y,hy⟩⟩ : Env (rt_model_l U h₀) 1) φ ↔
    Formula.satisfies
      (⟨fun _ => ⟨e.map y,e.mem.mpr hy⟩,fun _ => ⟨e.map y,e.mem.mpr hy⟩⟩ :
        Env (rt_model_l (e.map U) h₁) 1) φ := by
  let h₀ : Nonempty {x : N.Domain // N.mem x U} := ⟨⟨y,hy⟩⟩
  let h₁ : Nonempty {x : M.Domain // M.mem x (e.map U)} := ⟨⟨e.map y,e.mem.mpr hy⟩⟩
  let L := rt_model_l U h₀
  let R := rt_model_l (e.map U) h₁
  let f (x : L.Domain) : R.Domain := ⟨e.map x.val,e.mem.mpr x.property⟩
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨a,ha,eq⟩ := (e.full U x.val).mp x.property
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  have rel (a b : L.Domain) : L.mem a b ↔ R.mem (f a) (f b) := e.mem.symm
  exact formula_image_l f onto rel φ
    (⟨fun _ => ⟨y,hy⟩,fun _ => ⟨y,hy⟩⟩ : Env L 1)

/-- A raw one-variable sentence is invariant under choosing another
name of the same actual value in an internal coded collapse. This
is useful for the existential chart query: its upper chart need not
reuse the arbitrary name obtained when forming the source code. -/
theorem gh_formula_same_named_value {D P Y F x : M.Domain}
    (hne : ∃ a, M.mem a D) (h : Wc_map_d D P Y F)
    (congr : ∀ a b, M.mem a D → M.mem b D → GhPredEq D P a b →
      ∀ p, M.mem p D → Rd_entry_d a p P → Rd_entry_d b p P)
    (a b : (smdl_structure_l I (R := P) hne).Domain)
    (ax : Rd_entry_d a.val x F) (bx : Rd_entry_d b.val x F) (φ : Formula 1 1) :
    let L := smdl_structure_l I (R := P) hne
    Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env L 1) φ ↔
      Formula.satisfies (⟨fun _ => b,fun _ => b⟩ : Env L 1) φ := by
  let k := ZF.modelsKP Z
  let L := smdl_structure_l I (R := P) hne
  have xY := (h.function.bound_l ax).2
  let ny : Nonempty {v : M.Domain // M.mem v Y} := ⟨⟨x,xY⟩⟩
  let U := rt_model_l Y ny
  obtain ⟨f,edges,_,read⟩ := collapse_formula Z hne h congr ny
  have fa : f a = (⟨x,xY⟩ : U.Domain) :=
    Subtype.ext ((fn0_function_l k h.function).1.2 _ _ _ (edges a) ax)
  have fb : f b = (⟨x,xY⟩ : U.Domain) :=
    Subtype.ext ((fn0_function_l k h.function).1.2 _ _ _ (edges b) bx)
  let ρ : Env L 1 := ⟨fun _ => a,fun _ => a⟩
  let η : Env L 1 := ⟨fun _ => b,fun _ => b⟩
  have eq : image_env_l f ρ = image_env_l f η :=
    Env.mk.injEq .. |>.mpr ⟨funext (fun _ => fa.trans fb.symm),funext (fun _ => fa.trans fb.symm)⟩
  have bR := read φ η
  rw [← eq] at bR
  exact (read φ ρ).trans bR.symm

#print axioms gh_set_level_formula_map
#print axioms gh_formula_same_named_value
end UltimateL.Intro.RankMarker
