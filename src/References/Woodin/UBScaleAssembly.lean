import YesMetaZFC.SetTheory.Stationary.SingleTowerNames
import YesMetaZFC.Tactic.DSL

/-! The actual ground assembly step in Steel Lemma 4.5(2). A supplied
ground family of representative graphs on one generic condition is
transposed by internal Replacement. Loś then reads the desired actual
classes at all corresponding ground points. Uniform selection of that
family modulo the lifted measure is a separate preceding step. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

private set_predicate AtValue / atValue_m (A F z s u a) in M :=
  ⟪(u ∈ A ∧ ∃ g, rd_entry0_sat_l(u,g,F) ∧ rd_entry0_sat_l(s,a,g)) ∨
    (u ∉ A ∧ Formula.satisfies_extensionalEq_iff_eq(a,z))⟫

private set_predicate AtGraph / atGraph_m (X A F z s g) in M :=
  ⟪∀ u a, rd_entry0_sat_l(u,a,g) ↔ u ∈ X ∧ AtValue(A,F,z,s,u,a)⟫

include Z in
theorem transpose_ground_reps {X A p θ B F z : M.Domain}
    (sub : M.MemberSubset A X) (space : M.IsFunctionSpace I B p θ)
    (ff : M.IsSetFunctionFromTo I F A B) (zθ : M.mem z θ) :
    ∃ S H, M.IsFunctionSpace I S X θ ∧ M.IsSetFunctionFromTo I H p S ∧
      ∀ s t u g a, Rd_entry_d s t H → Rd_entry_d u g F → Rd_entry_d s a g →
        Rd_entry_d u a t := by
  obtain ⟨S,ss⟩ := ZF.exists_functionSpace Z I X θ
  obtainₛ (point) H,hf,read := ⟪s ∈ p ↦ g ∈ S | g ∈ S ∧ AtGraph(X,A,F,z,s,g)⟫ using I
  case total =>
    intro s sp
    obtainₛ (point) g,gf,law := ⟪u ∈ X ↦ a ∈ θ | AtValue(A,F,z,s,u,a)⟫ using I
    case value =>
      intro u ux
      by_cases ua : M.mem u A
      · obtain ⟨t,tb,ut⟩ := ff.2.2 u ua
        obtain ⟨a,aθ,sa⟩ := ((space t).mp tb).2.2 s sp
        refine ⟨a,aθ,.inl ⟨ua,t,ut,sa⟩,?_⟩
        rintro a' (⟨_,t',ut',sa'⟩|⟨no,_⟩)
        · obtain rfl := ff.1.2 u t t' ut ut'
          exact ((space t).mp tb).1.2 s a a' sa sa'
        · exact (no ua).elim
      · exact ⟨z,zθ,.inr ⟨ua,rfl⟩,fun a' h => (h.resolve_left (fun y => ua y.1)).2.symm⟩
    exact ⟨g,(ss g).mpr gf,law⟩
  case unique =>
    rintro s _ g g' ⟨gs,rd⟩ ⟨gs',rd'⟩
    exact ((ss g).mp gs).1.1.eq_of_pairMember_iff Z.1 ((ss g').mp gs').1.1
      (fun u a => (rd u a).trans (rd' u a).symm)
  refine ⟨S,H,ss,hf,?_⟩
  intro s t u g a st ug sa
  have law := (read s t).mp st
  exact (law.2.2 u a).mpr ⟨sub u (ff.input_mem_of_pairMember ug),.inl
    ⟨ff.input_mem_of_pairMember ug,g,ug,sa⟩⟩


section RawAssembly
variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "IC" => kp_pair_l (ZF.modelsKP ZC)
variable {w δ V P R : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (rank : V_d IC δ V) (carrier : Ct_carrier_d IC w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l ZC order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l IC carrier) order gen)

include C hw rank carrier order gen in
theorem tower_common_support_assembly {X A p support θ B F z : M.Domain}
    (gp : J p) (un : M.IsUnionOf support p)
    (sub : M.MemberSubset A X) (space : M.IsFunctionSpace IC B p θ)
    (ff : M.IsSetFunctionFromTo IC F A B)
    (zθ : M.mem z θ) :
    ∃ H : N.Domain, (∀ X' θ', Ft_image_d ZC order gen X X' →
      Ft_image_d ZC order gen θ θ' → Fn0_d X' θ' H) ∧
      ∀ u g, Rd_entry_d u g F → ∀ u', Ft_image_d ZC order gen u u' →
      ∃ r : Ft_rep_m IC J, r.condition=p ∧ r.graph=g ∧
        Rd_entry_d u' (ft_class_l ZC order gen r) H := by
  obtain ⟨S,H,ss,hf,law⟩ := transpose_ground_reps ZC sub space ff zθ
  let r : Ft_rep_m IC J := ⟨p,support,un,H,hf.1,hf.2.1,gp⟩
  let out := ft_class_l ZC order gen r
  have points a (ga : J a) : ∃ t, M.mem t a := by
    obtain ⟨_,_,_,_,stat⟩ := (Ct_carrier_d.refines_l IC carrier).valid a (gen.proper a ga).1
    exact stat.2.2.1
  have transport {m : Nat} (φ : Formula 1 m) (closed : φ.FreeClosed) (ρ : Env N m)
      (rep : Fin m → Ft_rep_m IC J) (hosts : ∀ i, ρ.bound i = ft_class_l ZC order gen (rep i))
      (cover : Ft_cover_d ZC p rep)
      (truth : ∀ q, M.mem q p → ∃ w : Fin m → M.Domain,
        (∀ i, Ft_eval_d IC (rep i) q (w i)) ∧ Formula.satisfies (⟨w,fun _ => z⟩ : Env M m) φ) :
      Formula.satisfies ρ φ := by
    apply (source_core_sat_l φ ρ).mp
    apply (ft_los_l C hw rank (Ct_carrier_d.refines_l IC carrier) order gen _
      (source_core_closed_l φ closed) rep ρ hosts z).mpr
    exact ⟨p,gp,cover,fun q hq => (truth q hq).imp fun w h => ⟨h.1,(source_core_sat_l φ _).mpr h.2⟩⟩
  refine ⟨out,?_ ,?_⟩
  · intro X' θ' ximage timage
    obtain ⟨rx,px,cx⟩ := ft_const_on_rep_l ZC gp un X
    obtain ⟨rt,pt,ct⟩ := ft_const_on_rep_l ZC gp un θ
    have xeq := (ft_image_eq_l ZC order gen points ximage
      (show Ft_image_d ZC order gen X _ from ⟨rx,cx,rfl⟩)).mpr rfl
    have teq := (ft_image_eq_l ZC order gen points timage
      (show Ft_image_d ZC order gen θ _ from ⟨rt,ct,rfl⟩)).mpr rfl
    let φ := fn0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    let env : Env N 3 := ⟨Fin.cases X' (Fin.cases θ' (fun _ => out)),fun _ => out⟩
    let rep : Fin 3 → Ft_rep_m IC J := Fin.cases rx (Fin.cases rt (fun _ => r))
    have cover : Ft_cover_d ZC p rep :=
      Fin.cases (px.symm ▸ ft_le_refl_l un) (Fin.cases (pt.symm ▸ ft_le_refl_l un) (fun _ => ft_le_refl_l un))
    apply (fn0_sat_l ZN.1 env (.bound 0) (.bound 1) (.bound 2)).mp
    apply transport φ (fn0_m_freeClosed _ _ _ rfl rfl rfl) env rep
      (Fin.cases xeq (Fin.cases teq (fun _ => rfl))) cover
    intro q qp
    obtain ⟨t,ts,qt⟩ := hf.2.2 q qp
    let w : Fin 3 → M.Domain := Fin.cases X (Fin.cases θ (fun _ => t))
    refine ⟨w,Fin.cases (cx.eval_l ZC (cover 0) qp)
      (Fin.cases (ct.eval_l ZC (cover 1) qp)
      (fun _ => (r.eval_at_l IC ZC.1 qp).mpr qt)),?_⟩
    exact (fn0_sat_l ZC.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr
      (fn0_of_function_l (ZF.modelsKP ZC) ((ss t).mp ts))
  · intro u g ug u' uimage
    have gf := (space g).mp (ff.output_mem_of_pairMember ug)
    let rg : Ft_rep_m IC J := ⟨p,support,un,g,gf.1,gf.2.1,gp⟩
    refine ⟨rg,rfl,rfl,?_⟩
    obtain ⟨ru,pu,cu⟩ := ft_const_on_rep_l ZC gp un u
    have ueq := (ft_image_eq_l ZC order gen points uimage
      (show Ft_image_d ZC order gen u _ from ⟨ru,cu,rfl⟩)).mpr rfl
    let φ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    let env : Env N 3 := ⟨Fin.cases u' (Fin.cases (ft_class_l ZC order gen rg) (fun _ => out)),fun _ => out⟩
    let rep : Fin 3 → Ft_rep_m IC J := Fin.cases ru (Fin.cases rg (fun _ => r))
    have cover : Ft_cover_d ZC p rep :=
      Fin.cases (pu.symm ▸ ft_le_refl_l un) (Fin.cases (ft_le_refl_l un) (fun _ => ft_le_refl_l un))
    apply (rd_entry0_sat_l ZN.1 env (.bound 0) (.bound 1) (.bound 2)).mp
    apply transport φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) env rep
      (Fin.cases ueq (Fin.cases rfl (fun _ => rfl))) cover
    intro q qp
    obtain ⟨t,_,qt⟩ := hf.2.2 q qp
    obtain ⟨a,_,qa⟩ := gf.2.2 q qp
    let w : Fin 3 → M.Domain := Fin.cases u (Fin.cases a (fun _ => t))
    refine ⟨w,Fin.cases (cu.eval_l ZC (cover 0) qp)
      (Fin.cases ((rg.eval_at_l IC ZC.1 qp).mpr qa)
      (fun _ => (r.eval_at_l IC ZC.1 qp).mpr qt)),?_⟩
    exact (rd_entry0_sat_l ZC.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr
      (law q t u g a qt ug qa)

end RawAssembly
#print axioms transpose_ground_reps
#print axioms tower_common_support_assembly

end UltimateL.HODSeat.UBScaleSource
