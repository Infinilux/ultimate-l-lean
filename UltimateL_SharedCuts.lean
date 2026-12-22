import UltimateL_ReadSequences
import UltimateL_MatchComparison

/-! # Comparing ω-sequences via only the bounded generic fragments

The two filters need neither to be mutually generic nor to be sets in
one another's extensions. It suffices that each *bounded fragment* be
in the other extension. All ω-sequences of checked elements then agree,
including but not limited to the reals.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M D : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ P U X : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ord Z g

/-- Internal sets coding the bounded fragments, with no restriction on
elements outside the indicated ground cut. -/
def Keeps (δ : M.Domain) (G : M.Domain → Prop) (f : FullMap M D) : Prop :=
  ∀ β W, M.mem β δ → V_d I β W →
    ∃ h, ∀ p, M.mem p W → (D.mem (f.map p) h ↔ G p)

variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))
    (bounded : BoundedHits C w δ P U G)
    (ZD : D.Models ZF) (f : FullMap M D) (keep : Keeps C δ G f)
    (wf : WellFounded M.mem) (wfD : WellFounded D.mem)
local_alias "wfE" => forcing_wf Z wf ord g
include ground bounded ZD keep

theorem BoundedHits.transfer {a : E.Domain} (fn : Fn0_d (M:=E) (e.map w) (e.map X) a) :
    ∃ b, Fn0_d (M:=D) (f.map w) (f.map X) b ∧
      ground_map_l E wfE a = ground_map_l D wfD b := by
  obtain ⟨β,W,Y,T,hβ,rW,read⟩ := bounded.read C ord g e ground fn
  obtain ⟨h,holds⟩ := keep β W hβ rW
  let Y' := f.map Y
  let T' := f.map T
  let W' := f.map W
  obtainₛ b,hb := ⟪t ∈ Y' | ∃ p ∈ W', p ∈ h ∧ entry_sat_l(p,t,T')⟫
  have entry := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP Z)) ZD.1
  have same (x : M.Domain) : ground_map_l E wfE (e.map x) = ground_map_l D wfD (f.map x) :=
    FullMap.unique wf sg_extensional (e.composed (canonicalCopy ZE.1 wfE))
      (f.composed (canonicalCopy ZD.1 wfD)) x
  have eq : ground_map_l E wfE a = ground_map_l D wfD b := by
    apply SG_set.ext
    intro z
    rw [ground_map_full_l,ground_map_full_l]
    constructor
    · rintro ⟨u,mem,rfl⟩
      obtain ⟨p,t,gp,pw,ty,pt,rfl⟩ := (read u).mp mem
      exact ⟨f.map t,(hb _).mpr ⟨f.mem.mpr ty,f.map p,f.mem.mpr pw,(holds p pw).mpr gp,
        (entry p t T).mp pt⟩,(same t).symm⟩
    · rintro ⟨u,mem,rfl⟩
      obtain ⟨m,p,pw,ph,pt⟩ := (hb u).mp mem
      obtain ⟨t,ty,rfl⟩ := (f.full _ _).mp m
      obtain ⟨r,rw,rfl⟩ := (f.full _ _).mp pw
      exact ⟨e.map t,(read _).mpr ⟨r,t,(holds r rw).mp ph,rw,ty,(entry r t T).mpr pt,rfl⟩,same t⟩
  refine ⟨b,?_,eq⟩
  let l := canonicalCopy ZE.1 wfE
  let r := canonicalCopy ZD.1 wfD
  have graph := (fe_fn_image_l ZE.1 sg_extensional l.map l.inj l.full _ _ _).mp fn
  apply (fe_fn_image_l ZD.1 sg_extensional r.map r.inj r.full _ _ _).mpr
  change Fn0_d (M:=sg_structure) (ground_map_l D wfD (f.map w))
    (ground_map_l D wfD (f.map X)) (ground_map_l D wfD b)
  rw [← same w,← same X,← eq]
  exact graph

/-- In particular, the target need contain only each old cut of the
filter to contain every real of the source extension. -/
theorem BoundedHits.reals (hw : M.IsOmega w)
    {wE R : E.Domain} {wD S : D.Domain}
    (r : Baire_d (kp_pair_l (ZF.modelsKP ZE)) wE R)
    (s : Baire_d (kp_pair_l (ZF.modelsKP ZD)) wD S) :
    ∀ z, z ∈ ground_map_l E wfE R → z ∈ ground_map_l D wfD S := by
  have ew := KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP ZE) e.map e.inj e.full hw r.1
  have fw := KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP ZD) f.map f.inj f.full hw s.1
  subst wE wD
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (ground_map_full_l E wfE R z).mp hz
  have fa := fn0_of_function_l (ZF.modelsKP ZE) ((r.2 a).mp ha)
  obtain ⟨b,fb,eq⟩ := bounded.transfer C ord g e ground ZD f keep wf wfD fa
  exact (ground_map_full_l D wfD S _).mpr ⟨b,(s.2 _).mpr (fn0_function_l _ fb),eq.symm⟩

omit ground bounded ZD keep in
theorem check_map (Z : M.Models ZF) {P U : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P G) :
    ∃ i : FullMap M (extension_l M Z P U P G), ∀ x, Gval_d M P U P G x (i.map x) := by
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨k,ck,full,inj⟩ := check_map_l ord Z g gp
  exact ⟨⟨k,inj,full⟩,fun x => (gval_check_map_l ord Z g gp k ck x _).mpr rfl⟩

omit ground bounded ZD keep
section Both

variable (c : Context.{u}) (s : Window c) (h : Collapse c)
local_alias "Z₀" => ZFC.models_zf_l c.C
local_alias "D₀" => extension_l c.M Z₀ s.P s.U s.P s.J
local_alias "D₁" => Collapse.extension c h
local_alias "O₀" => ct_order_l Z₀ s.carrier s.order
local_alias "O₁" => Levy.poset Z₀ h.levy
local_alias "Z₁" => preserves_zf_l O₀ Z₀ s.generic
local_alias "Z₂" => Collapse.zf c h

/-- These hypotheses are about the filters and ground sets alone.
In particular, they do not require comparing the universes by a
generic factorization theorem or a common outer forcing. -/
def SharedCuts : Prop :=
  ∃ (i : FullMap c.M D₀) (k : FullMap c.M D₁), Keeps c.C c.δ s.J k ∧ Keeps c.C c.δ h.H i

theorem SharedCuts.reals (wf : WellFounded c.M.mem) (shared : SharedCuts c s h)
    {w₀ R : D₀.Domain} {w₁ S : D₁.Domain}
    (r : Baire_d (kp_pair_l (ZF.modelsKP Z₁)) w₀ R)
    (t : Baire_d (kp_pair_l (ZF.modelsKP Z₂)) w₁ S) :
    ground_map_l D₀ (Window.wf c s wf) R = ground_map_l D₁ (Collapse.wf c wf h) S := by
  obtain ⟨i,k,left,right⟩ := shared
  obtain ⟨e,ge⟩ := check_map Z₀ O₀ s.generic
  obtain ⟨f,gf⟩ := check_map Z₀ O₁ h.generic
  have bd₀ := tower_bounded_hits c.C c.omega c.woodin s.rank s.carrier s.order s.generic
  have bd₁ := Levy.bounded_hits c.C c.omega h.levy c.woodin s.rank h.generic
  apply SG_set.ext
  exact fun z => ⟨bd₀.reals c.C O₀ s.generic e ge Z₂ k left wf (Collapse.wf c wf h) c.omega r t z,
    bd₁.reals c.C O₁ h.generic f gf Z₁ i right wf (Window.wf c s wf) c.omega t r z⟩

end Both
end UltimateL.Sealing
