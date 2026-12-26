import UltimateL_WoodinSteelMatchedWitnessSection

/-! # Uniform Steel section closure for every matched parameter

Transfer the *one* bounded first-order assertion quantifying over all
ground universally Baire parameters. Unlike a list of ground instances,
its image applies also to ordinary UB parameters that are not images of
individual old sets. This does not prove the source-side closure. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing OrdinaryMeasures
universe u
variable {M : Structure.{u}}

def SteelSectionLaw (φ : HcTwoFormula 1) (S ω R A U : M.Domain) : Prop :=
  ∀ t, M.mem t U ↔ M.mem t R ∧ ∃ α B, M.IsOrdinal α ∧ HcWitnessAt S ω R A α B φ (fun _ => t)

def SteelSectionClosed (φ : HcTwoFormula 1) (Γ R ω S : M.Domain) : Prop :=
  ∀ A, M.mem A Γ → ∀ U, SteelSectionLaw φ S ω R A U → M.mem U Γ

private def pointVariables (i : Fin 5) : Fin 7 := [0,2,4,5,6].get i

private noncomputable def uniformLaw (φ : HcTwoFormula 1) : Formula 1 4 :=
  .forallE (.forallE (.imp (.mem (.bound 1) (.bound 2))
    (.imp (.forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 4))
        ((hcSavedAtPoint_m φ).rename pointVariables))))
      (.mem .newest (.bound 2)))))

private theorem uniformLaw_closed (φ : HcTwoFormula 1) : (uniformLaw φ).FreeClosed := by
  simp only [uniformLaw,Definitional.Formula.FreeClosed]
  exact ⟨⟨rfl,rfl⟩,⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename _ _).mpr (hcSavedAtPoint_closed φ)⟩,rfl,rfl⟩⟩

private theorem uniformLaw_read (z : M.Models ZF) (φ : HcTwoFormula 1) (ρ : Env M 4) :
    Formula.satisfies ρ (uniformLaw φ) ↔ SteelSectionClosed φ (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) := by
  simp only [uniformLaw,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename,hcSavedAtPoint_truth z]
  constructor
  · intro law A h U hu; exact law A U h hu
  · intro law A U h hu; exact law A h U hu

/-- Available for independently produced cofinal towers too: full real
sets across the two elementary targets need not be equal. -/
theorem steel_section_closed_elementary {D : Structure.{u}} {j : M.Domain → D.Domain}
    (z : M.Models ZF) (zd : D.Models ZF) (el : Elementary j) (φ : HcTwoFormula 1)
    (Γ R ω S : M.Domain) :
    SteelSectionClosed φ Γ R ω S ↔ SteelSectionClosed φ (j Γ) (j R) (j ω) (j S) := by
  let ρ : Env M 4 := ⟨fun i => [Γ,R,ω,S].get i,fun _ => Γ⟩
  exact (uniformLaw_read z φ ρ).symm.trans
    ((el _ (uniformLaw_closed φ) ρ).trans (uniformLaw_read zd φ (image_env_l j ρ)))

variable (c : Sealing.Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN
variable (a : CountablePresentation c.C w.order w.generic) (x : SteelNativeJensenChart c w a)
local_alias "H" => Collapse.extension c x.d.m.h
local_alias "ZH" => Collapse.zf c x.d.m.h
local_alias "L" => a.i.composed x.d.l

/-- On arbitrary matched parameters, identify the whole section from
all its real arguments. Neither input need come from a ground constant. -/
theorem steel_matched_section_set {A U : N.Domain} {A' U' : H.Domain}
    (param : L.map A = x.d.r.map A') (φ : HcTwoFormula 1)
    (n : SteelSectionLaw φ x.S (a.j c.w) (a.j x.R) A U)
    (o : SteelSectionLaw φ x.d.ordinarySeed x.d.m.u x.d.m.RH A' U') :
    L.map U = x.d.r.map U' := by
  have real : L.map (a.j x.R) = x.d.r.map x.d.m.RH := x.d.reals
  have cross (t : N.Domain) (r : H.Domain) (same : L.map t = x.d.r.map r) : N.mem t U ↔ H.mem r U' := by
    rw [n,o]
    apply and_congr
    · rw [← L.mem,← x.d.r.mem,same,real]
    · constructor
      · rintro ⟨α,B,oa,bw⟩
        obtain ⟨β,ob,idx⟩ := steel_native_jensen_ordinary_ordinals c w a x α oa
        obtain ⟨D,_,wd⟩ := (steel_native_fixed_height_witnesses c w a x param φ
          (fun _ => t) (fun _ => r) (fun _ => same) idx).1 B bw
        exact ⟨β,D,ob,wd⟩
      · rintro ⟨β,B,ob,bw⟩
        obtain ⟨α,oa,idx⟩ := steel_native_jensen_old_ordinals c w a x β ob
        obtain ⟨D,_,wd⟩ := (steel_native_fixed_height_witnesses c w a x param φ
          (fun _ => t) (fun _ => r) (fun _ => same) idx).2 B bw
        exact ⟨α,D,oa,wd⟩
  apply x.d.model.1.eq_of_same_members
  intro z
  constructor
  · intro h
    obtain ⟨t,tu,rfl⟩ := (L.full _ _).mp h
    obtain ⟨r,_,eq⟩ := (x.d.r.full _ _).mp (real ▸ L.mem.mpr (((n t).mp tu).1))
    exact (x.d.r.full _ _).mpr ⟨r,(cross t r eq.symm).mp tu,eq⟩
  · intro h
    obtain ⟨r,ru,rfl⟩ := (x.d.r.full _ _).mp h
    obtain ⟨t,_,eq⟩ := (L.full _ _).mp (real.symm ▸ x.d.r.mem.mpr (((o r).mp ru).1))
    exact (L.full _ _).mpr ⟨t,(cross t r eq).mpr ru,eq⟩

private set_predicate ChartSeed / chartSeed_m (Γ R S) in M :=
  ⟪∃ p, pair_sat_l(p,Γ,R) ∧ tc_sat_l(p,S)⟫

theorem steel_ground_section_closed_iff_ordinary_births {S : c.M.Domain} (s : Seed (M:=c.M) x.Γ x.R S)
    (φ : HcTwoFormula 1) :
    SteelSectionClosed φ x.Γ x.R c.w S ↔ ∀ A' : H.Domain, H.mem A' x.d.m.ΓH →
      ∀ U', SteelSectionLaw φ x.d.ordinarySeed x.d.m.u x.d.m.RH A' U' →
        HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=x.d.m.l) U' := by
  have el : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  let ρ : Env c.M 3 := ⟨fun i => [x.Γ,x.R,S].get i,fun _ => S⟩
  have ns : Seed (M:=N) (a.j x.Γ) (a.j x.R) (a.j S) :=
    (chartSeed_sat_l ZN.1 (image_env_l a.j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((el _ (chartSeed_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
        ((chartSeed_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr s))
  have se := ns.unique ZN x.seed
  have nat := steel_section_closed_elementary Z ZN el φ x.Γ x.R c.w S
  rw [se] at nat
  have family : L.map (a.j x.Γ) = x.d.r.map x.d.m.ΓH := x.d.families
  constructor
  · intro ground A' ha U' ou
    obtain ⟨A,ag,id⟩ := (L.full _ _).mp (family.symm ▸ x.d.r.mem.mpr ha)
    obtain ⟨U,nu⟩ := hc_saved_section_exists ZN x.S (a.j c.w) (a.j x.R) A φ
    have eq := steel_matched_section_set c w a x id φ nu ou
    exact (x.d.hom U').mpr (x.d.r.mem.mp (eq ▸ family ▸ L.mem.mpr ((nat.mp ground) A ag U nu)))
  · intro allU
    apply nat.mpr
    intro A ag U nu
    obtain ⟨A',ha,id⟩ := (x.d.r.full _ _).mp (family ▸ L.mem.mpr ag)
    obtain ⟨U',ou⟩ := hc_saved_section_exists ZH x.d.ordinarySeed x.d.m.u x.d.m.RH A' φ
    have eq := steel_matched_section_set c w a x id.symm φ nu ou
    exact L.mem.mp (eq.symm ▸ family.symm ▸ x.d.r.mem.mpr ((x.d.hom U').mp (allU A' ha U' ou)))

#print axioms steel_section_closed_elementary
#print axioms steel_ground_section_closed_iff_ordinary_births
end UltimateL.Intro.WeakCollapse
