import UltimateL_WoodinSteelMatchedOrdinalHeight

/-! # Compare the matched collapse to the native single-tower Jensen model

The matched ordinary generic is chosen by the independent countable
tower comparison, not by assuming its weak-sealing conclusion. The
result identifies all relative Jensen levels and gives an actual
isomorphism of the two relative membership structures, including over
externally ill-founded grounds. This is not, by itself, closure under
sets of reals or any assertion about the cofinal raw tower. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing OrdinaryMeasures
universe u
variable (c : Sealing.Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "ZE" => preserves_zf_l (ct_order_l Z w.carrier w.order) Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN
variable (a : CountablePresentation c.C w.order w.generic)

structure SteelNativeJensenChart where
  R : c.M.Domain
  Γ : c.M.Domain
  real : Baire_d I c.w R
  good : TopGamma (M:=c.M) c.w R Γ
  d : SteelMatchedSchedule c w a (a.i.map (a.j R)) (a.i.map (a.j Γ))
  S : N.Domain
  seed : Seed (M:=N) (a.j Γ) (a.j R) S
  seedEq : d.l.map (a.i.map S) = d.r.map d.ordinarySeed

/-- Input is exactly the independent Poveda §3.7 countable comparison
package; not its conclusion and no 4.9 or query-closure hypothesis. -/
theorem steel_native_jensen_chart (pr : PovedaWeakSealingCitation.TowerAndMatching.{u}) :
    Nonempty (SteelNativeJensenChart c w a) := by
  obtain ⟨R,real⟩ := baire_exists_l I Z c.omega
  obtain ⟨Γ,good⟩ := topGamma_exists Z c.w R
  obtain ⟨re,ga⟩ := countable_sealing c.C w.order w.generic c.omega c.woodin w.rank w.carrier a
    (pr.maximality c w a) real good (pr.steel c w a R Γ real good)
  obtain ⟨m⟩ := pr.matching c w a _ _ re ga
  obtain ⟨d⟩ := steel_schedule_matched_extensions c w a m
  obtain ⟨S,p,pair,tc⟩ := seed_exists ZN (a.j Γ) (a.j R)
  obtain ⟨q,hp,ht⟩ := d.seedH
  have se := trace_seed_agreement ZN (Collapse.zf c d.m.h) d.model (a.i.composed d.l) d.r
    (show (a.i.composed d.l).map (a.j Γ) = d.r.map d.m.ΓH from d.families)
    (show (a.i.composed d.l).map (a.j R) = d.r.map d.m.RH from d.reals) pair tc hp ht
  exact ⟨⟨R,Γ,real,good,d,S,⟨p,pair,tc⟩,se⟩⟩

variable (x : SteelNativeJensenChart c w a)
local_alias "H" => Collapse.extension c x.d.m.h
local_alias "ZH" => Collapse.zf c x.d.m.h
local_alias "L" => a.i.composed x.d.l

theorem steel_native_jensen_old_ordinals (β : H.Domain) (ob : H.IsOrdinal β) :
    ∃ α : N.Domain, N.IsOrdinal α ∧ L.map α = x.d.r.map β := by
  obtain ⟨t,ot,tt⟩ := every_ordinal_old Z (Levy.poset Z x.d.m.h.levy) x.d.m.h.generic x.d.m.l x.d.m.checked ob
  obtain ⟨p,op,pe⟩ := steel_single_tower_hits_old_ordinal c w a ot
  exact ⟨p,op,(congrArg x.d.l.map pe).trans ((x.d.commute t ot).trans (congrArg x.d.r.map tt))⟩

theorem steel_native_jensen_ordinary_ordinals (α : N.Domain) (oa : N.IsOrdinal α) :
    ∃ β : H.Domain, H.IsOrdinal β ∧ L.map α = x.d.r.map β := by
  have o := (image_ordinal_kp_iff_l a.i.map a.i.inj a.i.full (ZF.modelsKP ZN) (ZF.modelsKP ZE)).mp oa
  exact compare_ordinals Z (ct_order_l Z w.carrier w.order) w.generic ZH a.e a.ground
    x.d.m.l x.d.l x.d.r x.d.commute _ o

theorem steel_native_jensen_exact_layer (β : H.Domain) (ord : H.IsOrdinal β) :
    ∃ α : N.Domain, N.IsOrdinal α ∧ L.map α = x.d.r.map β ∧
      ∃ U V, Ja_d x.S α U ∧ Ja_d x.d.ordinarySeed β V ∧ L.map U = x.d.r.map V := by
  obtain ⟨α,oa,id⟩ := steel_native_jensen_old_ordinals c w a x β ord
  exact ⟨α,oa,id,ja_common_layer_l (ZF.models_kpi_l ZN) (ZF.models_kpi_l ZH)
    (ZF.models_kpi_l x.d.model) L.map L.inj L.full x.d.r.map x.d.r.inj x.d.r.full x.seedEq id oa ord⟩

/-- Actual relative isomorphism; the two relative models still have
their own internal nonstandard ordinals. All displayed equalities are
in the same concrete ambient chart that carries the tower schedule. -/
theorem steel_native_jensen_isomorphism :
    let A := relativeModel ZN x.S
    let B := relativeModel ZH x.d.ordinarySeed
    ∃ f : A.Domain → B.Domain, (Function.Injective f ∧ Function.Surjective f) ∧
      (∀ i, L.map i.val = x.d.r.map (f i).val) ∧
      (∀ i j, A.mem i j ↔ B.mem (f i) (f j)) ∧
      ∀ {n}, ∀ φ : Formula 1 n, ∀ ρ : Env A n, Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l f ρ) φ := by
  let A := relativeModel ZN x.S
  let B := relativeModel ZH x.d.ordinarySeed
  have kp := ZF.models_kpi_l x.d.model
  have toRight (i : A.Domain) : ∃ j : B.Domain, L.map i.val = x.d.r.map j.val := by
    obtain ⟨y,hy,h⟩ := relative_member_of_cofinal (ZF.models_kpi_l ZN) (ZF.models_kpi_l ZH) kp L x.d.r
      (.of_exact (steel_native_jensen_ordinary_ordinals c w a x)) x.seedEq i.property
    exact ⟨⟨y,hy⟩,h⟩
  have toLeft (j : B.Domain) : ∃ i : A.Domain, x.d.r.map j.val = L.map i.val := by
    obtain ⟨y,hy,h⟩ := relative_member_of_cofinal (ZF.models_kpi_l ZH) (ZF.models_kpi_l ZN) kp x.d.r L
      (.of_exact (fun β o => (steel_native_jensen_old_ordinals c w a x β o).imp fun _ h => ⟨h.1,h.2.symm⟩))
      x.seedEq.symm j.property
    exact ⟨⟨y,hy⟩,h⟩
  obtain ⟨f,align⟩ := Classical.axiomOfChoice toRight
  have inj : Function.Injective f := fun i j eq => Subtype.ext (L.inj
    ((align i).trans ((congrArg (fun t : B.Domain => x.d.r.map t.val) eq).trans (align j).symm)))
  have sur : Function.Surjective f := fun j => by
    obtain ⟨i,h⟩ := toLeft j
    exact ⟨i,Subtype.ext (x.d.r.inj ((align i).symm.trans h.symm))⟩
  have mem (i j : A.Domain) : A.mem i j ↔ B.mem (f i) (f j) := by
    change N.mem i.val j.val ↔ H.mem (f i).val (f j).val
    rw [← L.mem,← x.d.r.mem,align,align]
  exact ⟨f,⟨inj,sur⟩,align,mem,fun φ ρ => formula_image_l f sur mem φ ρ⟩

/-- Read a relative ordinary real set and its true birth question in
the same stationary tower, without assuming that it has a birth. -/
theorem steel_native_read_relative_birth {A : H.Domain} (sub : H.MemberSubset A x.d.m.RH)
    (la : La_d x.d.ordinarySeed A) :
    ∃ B : N.Domain, N.MemberSubset B (a.j x.R) ∧ La_d x.S B ∧ L.map B = x.d.r.map A ∧
      (HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=x.d.m.l) A ↔ N.mem B (a.j x.Γ)) := by
  have ord := CofinalCommonIndices.of_exact (e:=x.d.r) (f:=L)
    (fun β o => (steel_native_jensen_old_ordinals c w a x β o).imp fun _ h => ⟨h.1,h.2.symm⟩)
  obtain ⟨B,s,l,id⟩ := relative_subset_member_of_cofinal (ZF.models_kpi_l ZH) (ZF.models_kpi_l ZN)
    (ZF.models_kpi_l x.d.model) x.d.r L ord x.d.reals.symm x.seedEq.symm sub la
  refine ⟨B,s,l,id.symm,(x.d.hom A).trans ?_⟩
  rw [← x.d.r.mem,← L.mem,← id,show L.map (a.j x.Γ) = x.d.r.map x.d.m.ΓH from x.d.families]

#print axioms steel_native_jensen_chart
#print axioms steel_native_jensen_isomorphism
#print axioms steel_native_read_relative_birth
end UltimateL.Intro.WeakCollapse
