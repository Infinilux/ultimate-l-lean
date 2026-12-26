import UltimateL_WoodinGHSteelStationaryCore

/-! The representative transpose used by the stationary tower scale construction. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section Transpose
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
  (gen : Generic_d M P U P G)
  (hw : M.IsOmega w) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I w V P) (pres : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include hw rank carrier in
private theorem steel_same_stationary_los3 {p : M.Domain} (pg : G p)
    (f : Formula 1 3) (closed : f.FreeClosed)
    (r : Fin 3 → Ft_rep_m I G) (common : ∀ k, (r k).condition = p)
    (truth : ∀ z, M.mem z p → ∃ a : Fin 3 → M.Domain,
      (∀ k, Rd_entry_d z (a k) (r k).graph) ∧
      Formula.satisfies (⟨a,fun _ => p⟩ : Env M 3) f) :
    Formula.satisfies (⟨fun i => ft_class_l Z order gen (r i),
      fun _ => ft_class_l Z order gen (r 0)⟩ : Env N 3) f := by
  let ψ := source_core_l f
  let ρ : Env N 3 := ⟨fun i => ft_class_l Z order gen (r i),fun _ => ft_class_l Z order gen (r 0)⟩
  have cover : Ft_cover_d Z p r := fun k => (common k) ▸ ft_le_refl_l (r k).union
  have holds : Ft_holds_d Z ψ r p := ⟨p,pg,cover,fun z zp => by
    obtain ⟨a,ar,fr⟩ := truth z zp
    exact ⟨a,fun i => (((r i).eval_at_l I Z.1 ((common i).symm ▸ zp)).mpr (ar i)),
      (source_core_sat_l f (⟨a,fun _ => p⟩ : Env M 3)).mpr fr⟩⟩
  exact (source_core_sat_l f ρ).mp ((ft_los_l C hw rank (Ct_carrier_d.refines_l I carrier)
    order gen ψ (source_core_closed_l f closed) r ρ (fun _ => rfl) p).mpr holds)

include carrier in
private theorem steel_const_at_same_stationary (p : M.Domain) (pg : G p) (x : M.Domain) :
    ∃ r : Ft_rep_m I G, r.condition=p ∧ Ft_const_d I x r ∧
      Ft_image_d Z order gen x (ft_class_l Z order gen r) := by
  obtain ⟨_,Y,_,uni,_⟩ := ((carrier p).mp (gen.proper p pg).1).1
  obtain ⟨B,bs⟩ := KP.exists_singleton (ZF.modelsKP Z) x
  obtain ⟨f,ff,fr⟩ := ZF.exists_constantFunction Z I (source:=p) ((bs x).mpr rfl)
  let r : Ft_rep_m I G := ⟨p,Y,uni,f,ff.1,ff.2.1,pg⟩
  have const : Ft_const_d I x r := fun u up => (fr u x).mpr ⟨up,rfl⟩
  exact ⟨r,rfl,const,r,const,rfl⟩

set_option maxHeartbeats 1200000 in
set_predicate GhSteelTranspose / ghSteelTranspose_m (B S F z h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,B,S) ∧
    ∀ u v, rd_entry0_sat_l(u,v,h) ↔ u ∈ B ∧ ∃ f, rd_entry0_sat_l(u,f,F) ∧ rd_entry0_sat_l(z,v,f)⟫

include hw rank carrier in
set_option maxHeartbeats 2600000 in
/-- Steel DMT 4.5(2)'s transpose on a single actual stationary
condition. Rows are set functions on that condition in the ground.
The resulting function belongs to the stationary target itself,
not merely to the ambient generic extension. -/
theorem steel_ct_uniform_transpose {p B S F D : M.Domain} (pg : G p)
    (fam : M.IsSetFunctionFromTo I F B D)
    (charts : ∀ u f, Rd_entry_d u f F → M.IsSetFunctionFromTo I f p S) :
    ∃ h : N.Domain, N.IsSetFunctionFromTo J h (pres.j B) (pres.j S) ∧
      ∀ u f (_uf : Rd_entry_d u f F) (r : Ft_rep_m I G),
        r.condition=p → r.graph=f → N.PairMember J (pres.j u) (ft_class_l Z order gen r) h := by
  have points q (qg : G q) : ∃ z, M.mem z q := by
    obtain ⟨_,_,_,_,st⟩ := ((carrier q).mp (gen.proper q qg).1).1
    exact st.2.2.1
  have fixed x (r : Ft_rep_m I G) (rx : Ft_image_d Z order gen x (ft_class_l Z order gen r)) :
      ft_class_l Z order gen r = pres.j x :=
    (ft_image_eq_l Z order gen points rx (pres.image x)).mpr rfl
  obtain ⟨_,A,_,uni,_⟩ := ((carrier p).mp (gen.proper p pg).1).1
  obtainₛ W,wW,H,hf,form := ⟪z ∈ p ↦ h | GhSteelTranspose(B,S,F,z,h)⟫ using I
  case total =>
    intro z zp
    obtainₛ (point) h,ff,hr := ⟪u ∈ B ↦ v ∈ S | ∃ f, rd_entry0_sat_l(u,f,F) ∧ rd_entry0_sat_l(z,v,f)⟫ using I
    case value =>
      intro u ub
      obtain ⟨f,_,uf⟩ := fam.2.2 u ub
      obtain ⟨v,vs,zv⟩ := (charts u f uf).2.2 z zp
      refine ⟨v,vs,⟨f,uf,zv⟩,?_⟩
      rintro a ⟨g,ug,za⟩
      obtain rfl := fam.1.2 _ _ _ uf ug
      exact (charts u f uf).1.2 _ _ _ zv za
    exact ⟨h,ff,hr⟩
  case unique =>
    rintro z zp h k ⟨hf,hr⟩ ⟨kf,kr⟩
    exact hf.1.1.eq_of_pairMember_iff Z.1 kf.1.1 (fun u v => (hr u v).trans (kr u v).symm)
  let h : Ft_rep_m I G := ⟨p,A,uni,H,hf.1,hf.2.1,pg⟩
  obtain ⟨cB,cpB,kB,imB⟩ := steel_const_at_same_stationary C order gen carrier p pg B
  obtain ⟨cS,cpS,kS,imS⟩ := steel_const_at_same_stationary C order gen carrier p pg S
  let func : Formula 1 3 := Formula.isFunctionFromTo kpair_convention_l (.bound 0) (.bound 1) (.bound 2)
  have fc : func.FreeClosed := by simp -implicitDefEqProofs [func]
  let r : Fin 3 → Ft_rep_m I G := Fin.cases h (Fin.cases cB (Fin.cases cS Fin.elim0))
  have rc : ∀ k, (r k).condition=p :=
    Fin.cases rfl (Fin.cases cpB (Fin.cases cpS (fun i => Fin.elim0 i)))
  have fn : N.IsSetFunctionFromTo J (ft_class_l Z order gen h) (pres.j B) (pres.j S) := by
    rw [← fixed B cB imB,← fixed S cS imS]
    apply (Formula.satisfies_isFunctionFromTo_iff J ZN.1 (⟨fun i => ft_class_l Z order gen (r i),
      fun _ => ft_class_l Z order gen h⟩ : Env N 3) (.bound 0) (.bound 1) (.bound 2)).mp
    apply steel_same_stationary_los3 C order gen hw rank carrier pg func fc r rc
    intro z zp
    obtain ⟨k,_,zk⟩ := hf.2.2 z zp
    have ok := ((form z k).mp zk).2.1
    let v : Fin 3 → M.Domain := Fin.cases k (Fin.cases B (Fin.cases S Fin.elim0))
    refine ⟨v,?_,(Formula.satisfies_isFunctionFromTo_iff I Z.1
      (⟨v,fun _ => p⟩ : Env M 3) (.bound 0) (.bound 1) (.bound 2)).mpr ok⟩
    exact Fin.cases zk (Fin.cases (kB z (cpB.symm ▸ zp))
      (Fin.cases (kS z (cpS.symm ▸ zp)) (fun i => Fin.elim0 i)))
  refine ⟨ft_class_l Z order gen h,fn,?_⟩
  intro u f uf q qp qf
  obtain ⟨cu,cup,cuconst,icu⟩ := steel_const_at_same_stationary C order gen carrier p pg u
  let reads : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have closed : reads.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  let reps : Fin 3 → Ft_rep_m I G := Fin.cases cu (Fin.cases q (Fin.cases h Fin.elim0))
  have rep : ∀ k, (reps k).condition=p :=
    Fin.cases cup (Fin.cases qp (Fin.cases rfl (fun i => Fin.elim0 i)))
  rw [← fixed u cu icu]
  apply (rd_entry0_sat_l ZN.1 (⟨fun i => ft_class_l Z order gen (reps i),
    fun _ => ft_class_l Z order gen cu⟩ : Env N 3) (.bound 0) (.bound 1) (.bound 2)).mp
  apply steel_same_stationary_los3 C order gen hw rank carrier pg reads closed reps rep
  intro z zp
  obtain ⟨a,_,za⟩ := (charts u f uf).2.2 z zp
  obtain ⟨k,_,zk⟩ := hf.2.2 z zp
  have uk : Rd_entry_d u a k := (((form z k).mp zk).2.2 u a).mpr ⟨fam.input_mem_of_pairMember uf,f,uf,za⟩
  let v : Fin 3 → M.Domain := Fin.cases u (Fin.cases a (Fin.cases k Fin.elim0))
  refine ⟨v,?_,(rd_entry0_sat_l Z.1 (⟨v,fun _ => p⟩ : Env M 3)
    (.bound 0) (.bound 1) (.bound 2)).mpr uk⟩
  exact Fin.cases (cuconst z (cup.symm ▸ zp))
    (Fin.cases (qf.symm ▸ za) (Fin.cases zk (fun i => Fin.elim0 i)))

end Transpose


#print axioms steel_ct_uniform_transpose
end UltimateL.Sealing.Measure
