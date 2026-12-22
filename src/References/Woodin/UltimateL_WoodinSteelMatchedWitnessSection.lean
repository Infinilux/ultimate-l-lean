import UltimateL_WoodinSteelMatchedNativeJensen
import UltimateL_WoodinSteelInternalRankWitness

/-! # Actual fixed-height set-witness transfer in the matched ordinary generic -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing OrdinaryMeasures
universe u v
variable {D : Structure.{u}} {F : Structure.{v}}

private theorem wholeWindow (C : D.Models ZFC) (f : FullMap D F) {ω R : D.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω R) :
    ∃ a : SteelHCWindow D D F, a.inside = FullMap.identity D ∧ a.out = f ∧ a.w = ω ∧ a.R = R := by
  let z := ZFC.models_zf_l C
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain ⟨χ,hs,_⟩ := ZF.cardinalSuccessor_existsUnique z I (real.1.isOrdinal k)
  have lim := ZF.infiniteCardinal_isLimitOrdinal z I real.1 (ZF.omega_cardinal_l I z real.1)
    ⟨hs.1,ZF.exists_inclusionInjection z I (hs.1.1.transitive.memberSubset hs.2.1)⟩
  obtain ⟨H,hH⟩ := ZF.h_exists_l I z hs.1
  obtain ⟨a,b,ix⟩ := kc_index_exists_l z real.1
  obtain ⟨zero,empty,zw⟩ := real.1.1.1
  exact ⟨⟨FullMap.identity D,f,z,ω,zero,a,b,R,H,χ,real.1,empty,zw,ix,real,
    ZFC.dc_l I C real.1,lim,hs.2.1,hH⟩,rfl,rfl,rfl,rfl⟩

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

private theorem nativeBaire : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (a.j c.w) (a.j x.R) := by
  have el : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  let ρ : Env c.M 2 := ⟨fun i => [c.w,x.R].get i,fun _ => c.w⟩
  exact (baire_sat_l _ ZN.1 (image_env_l a.j ρ) (.bound 0) (.bound 1)).mp
    ((el _ (baire_m_freeClosed _ _ rfl rfl) ρ).mp
      ((baire_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr x.real))

set_option maxHeartbeats 1200000 in
theorem steel_native_fixed_height_witnesses
    {A : N.Domain} {A' : H.Domain} (param : L.map A = x.d.r.map A')
    {n : Nat} (φ : HcTwoFormula n) (v : Fin n → N.Domain) (v' : Fin n → H.Domain)
    (same : ∀ i, L.map (v i) = x.d.r.map (v' i)) {α : N.Domain} {β : H.Domain}
    (idx : L.map α = x.d.r.map β) :
    (∀ B, HcWitnessAt x.S (a.j c.w) (a.j x.R) A α B φ v →
      ∃ B' : H.Domain, L.map B = x.d.r.map B' ∧ HcWitnessAt x.d.ordinarySeed x.d.m.u x.d.m.RH A' β B' φ v') ∧
    ∀ B' : H.Domain, HcWitnessAt x.d.ordinarySeed x.d.m.u x.d.m.RH A' β B' φ v' →
      ∃ B, L.map B = x.d.r.map B' ∧ HcWitnessAt x.S (a.j c.w) (a.j x.R) A α B φ v := by
  obtain ⟨l,li,lo,lw,lR⟩ := wholeWindow CN L (nativeBaire c w a x)
  let CH := preserves_zfc_l (Levy.poset Z x.d.m.h.levy) c.C x.d.m.h.generic
  obtain ⟨r,ri,ro,rw,rR⟩ := wholeWindow CH x.d.r x.d.m.realH
  have eq : l.out.map l.R = r.out.map r.R := by rw [lo,ro,lR,rR]; exact x.d.reals
  have se : l.out.map x.S = r.out.map x.d.ordinarySeed := lo ▸ ro ▸ x.seedEq
  have par : l.out.map A = r.out.map A' := by rwa [lo,ro]
  have ord : l.out.map α = r.out.map β := by rwa [lo,ro]
  have tt i : l.out.map (v i) = r.out.map (v' i) := by rw [lo,ro]; exact same i
  constructor
  · intro B hb
    have h : HcWitnessAt (l.inside.map x.S) (l.inside.map l.w) (l.inside.map l.R) (l.inside.map A)
      (l.inside.map α) B φ (l.inside.map ∘ v) := by simpa only [li,lw,lR,FullMap.identity,Function.id_comp,id_eq] using hb
    obtain ⟨Q,T,hT,image,truth⟩ := steel_native_chart_reads_witness r l x.d.model
      (ZF.models_kpi_l ZH) (ZF.models_kpi_l ZN) eq.symm se.symm par.symm ord.symm φ v' v (fun i => (tt i).symm) h
    rw [li] at hT
    change T = B at hT
    subst T
    refine ⟨Q,?_,?_⟩
    · rw [ro,lo] at image; exact image.symm
    · simpa only [ri,rw,rR,FullMap.identity,Function.id_comp,id_eq] using truth
  · intro B hb
    have h : HcWitnessAt (r.inside.map x.d.ordinarySeed) (r.inside.map r.w) (r.inside.map r.R) (r.inside.map A')
      (r.inside.map β) B φ (r.inside.map ∘ v') := by simpa only [ri,rw,rR,FullMap.identity,Function.id_comp,id_eq] using hb
    obtain ⟨Q,T,hT,image,truth⟩ := steel_native_chart_reads_witness l r x.d.model
      (ZF.models_kpi_l ZN) (ZF.models_kpi_l ZH) eq se par ord φ v v' tt h
    rw [ri] at hT
    change T = B at hT
    subst T
    refine ⟨Q,?_,?_⟩
    · rwa [lo,ro] at image
    · simpa only [li,lw,lR,FullMap.identity,Function.id_comp,id_eq] using truth

private set_predicate RealPairSeed / realPairSeed_m (Γ R S) in D :=
  ⟪∃ p, pair_sat_l(p,Γ,R) ∧ tc_sat_l(p,S)⟫

private theorem constSeed {Γ R S : c.M.Domain} (s : Seed (M:=c.M) Γ R S) :
    Seed (M:=N) (a.j Γ) (a.j R) (a.j S) := by
  have el : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  let ρ : Env c.M 3 := ⟨fun i => [Γ,R,S].get i,fun _ => S⟩
  exact (realPairSeed_sat_l ZN.1 (image_env_l a.j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (realPairSeed_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
      ((realPairSeed_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr s))

private noncomputable def sectionLaw (φ : HcTwoFormula 1) : Formula 1 5 :=
  .forallE (.iff (.mem .newest (.bound 5)) (.conj (.mem .newest (.bound 2))
    ((hcSavedAtPoint_m φ).rename Fin.castSucc)))

private theorem sectionLaw_closed (φ : HcTwoFormula 1) : (sectionLaw φ).FreeClosed :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename _ _).mpr (hcSavedAtPoint_closed φ)⟩

private theorem sectionLaw_read {M : Structure.{u}} (z : M.Models ZF) (φ : HcTwoFormula 1) (ρ : Env M 5) :
    Formula.satisfies ρ (sectionLaw φ) ↔ ∀ t, M.mem t (ρ.bound 4) ↔ M.mem t (ρ.bound 1) ∧
      ∃ α B, M.IsOrdinal α ∧ HcWitnessAt (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) α B φ (fun _ => t) := by
  simp only [sectionLaw,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename,hcSavedAtPoint_truth z]
  rfl

private theorem transferSection {A S U : c.M.Domain} (φ : HcTwoFormula 1)
    (law : ∀ t, c.M.mem t U ↔ c.M.mem t x.R ∧
      ∃ α B, c.M.IsOrdinal α ∧ HcWitnessAt S c.w x.R A α B φ (fun _ => t)) :
    ∀ t, N.mem t (a.j U) ↔ N.mem t (a.j x.R) ∧
      ∃ α B, N.IsOrdinal α ∧ HcWitnessAt (a.j S) (a.j c.w) (a.j x.R) (a.j A) α B φ (fun _ => t) := by
  let ρ : Env c.M 5 := ⟨fun i => [A,x.R,c.w,S,U].get i,fun _ => A⟩
  have el : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  exact (sectionLaw_read ZN φ (image_env_l a.j ρ)).mp ((el _ (sectionLaw_closed φ) ρ).mp
    ((sectionLaw_read Z φ ρ).mpr law))

private theorem constMem (p q : c.M.Domain) : c.M.mem p q ↔ N.mem (a.j p) (a.j q) := by
  have el : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  let ρ : Env c.M 2 := ⟨fun i => [p,q].get i,fun _ => p⟩
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((el (.mem .newest (.bound 1)) (by decide) ρ).trans (Formula.satisfies_mem_iff (image_env_l a.j ρ) .newest (.bound 1)))

set_option maxHeartbeats 1600000 in
/-- The image equality is for the ENTIRE ordinary section, not only its
ground reals. Section homogeneity is not assumed. If it is supplied
separately then this gives actual ordinary births, with an iff. -/
theorem steel_ground_full_witness_section {A : c.M.Domain} (oldUB : c.M.mem A x.Γ) (φ : HcTwoFormula 1) :
    ∃ S U : c.M.Domain, Seed (M:=c.M) x.Γ x.R S ∧
      (∀ t, c.M.mem t U ↔ c.M.mem t x.R ∧ ∃ α B, c.M.IsOrdinal α ∧ HcWitnessAt S c.w x.R A α B φ (fun _ => t)) ∧
      ∃ A' U' : H.Domain, H.mem A' x.d.m.ΓH ∧ L.map (a.j A) = x.d.r.map A' ∧
        (∀ t, H.mem t U' ↔ H.mem t x.d.m.RH ∧ ∃ β B, H.IsOrdinal β ∧
          HcWitnessAt x.d.ordinarySeed x.d.m.u x.d.m.RH A' β B φ (fun _ => t)) ∧
        L.map (a.j U) = x.d.r.map U' ∧
        (HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=x.d.m.l) U' ↔ c.M.mem U x.Γ) := by
  obtain ⟨S,s⟩ := seed_exists Z x.Γ x.R
  obtain ⟨U,law⟩ := hc_saved_section_exists Z S c.w x.R A φ
  have jlaw := transferSection c w a x φ law
  have eqS := (constSeed c w a s).unique ZN x.seed
  rw [eqS] at jlaw
  have family : L.map (a.j x.Γ) = x.d.r.map x.d.m.ΓH := x.d.families
  have real : L.map (a.j x.R) = x.d.r.map x.d.m.RH := x.d.reals
  have na := (constMem c w a A x.Γ).mp oldUB
  obtain ⟨A',ha,ah⟩ := (x.d.r.full _ _).mp (family ▸ L.mem.mpr na)
  obtain ⟨U',ulaw⟩ := hc_saved_section_exists ZH x.d.ordinarySeed x.d.m.u x.d.m.RH A' φ
  have cross (t : N.Domain) (r : H.Domain) (same : L.map t = x.d.r.map r) :
      N.mem t (a.j U) ↔ H.mem r U' := by
    rw [jlaw,ulaw]
    apply and_congr
    · rw [← L.mem,← x.d.r.mem,same,real]
    · constructor
      · rintro ⟨α,B,oa,bw⟩
        obtain ⟨β,ob,idx⟩ := steel_native_jensen_ordinary_ordinals c w a x α oa
        obtain ⟨D,_,wd⟩ := (steel_native_fixed_height_witnesses c w a x ah.symm φ
          (fun _ => t) (fun _ => r) (fun _ => same) idx).1 B bw
        exact ⟨β,D,ob,wd⟩
      · rintro ⟨β,B,ob,bw⟩
        obtain ⟨α,oa,idx⟩ := steel_native_jensen_old_ordinals c w a x β ob
        obtain ⟨D,_,wd⟩ := (steel_native_fixed_height_witnesses c w a x ah.symm φ
          (fun _ => t) (fun _ => r) (fun _ => same) idx).2 B bw
        exact ⟨α,D,oa,wd⟩
  have eq := x.d.model.1.eq_of_same_members (L.map (a.j U)) (x.d.r.map U') (fun z => by
    constructor
    · intro h
      obtain ⟨t,tu,rfl⟩ := (L.full _ _).mp h
      have tR := ((jlaw t).mp tu).1
      obtain ⟨r,_,eq⟩ := (x.d.r.full _ _).mp (real ▸ L.mem.mpr tR)
      exact (x.d.r.full _ _).mpr ⟨r,(cross t r eq.symm).mp tu,eq⟩
    · intro h
      obtain ⟨r,ru,rfl⟩ := (x.d.r.full _ _).mp h
      have rR := ((ulaw r).mp ru).1
      obtain ⟨t,_,eq⟩ := (L.full _ _).mp (real.symm ▸ x.d.r.mem.mpr rR)
      exact (L.full _ _).mpr ⟨t,(cross t r eq).mpr ru,eq⟩)
  refine ⟨S,U,s,law,A',U',ha,ah.symm,ulaw,eq,(x.d.hom U').trans ?_⟩
  rw [← x.d.r.mem,← eq,← family,L.mem,← constMem c w a]

#print axioms steel_ground_full_witness_section
#print axioms steel_native_fixed_height_witnesses
end UltimateL.Intro.WeakCollapse
