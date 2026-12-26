import UBRelativeSecondTransfer
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- This is weaker than the conclusion of Larson 7.10(2b): the first
uncountable cardinal of L(P,x), viewed in L(S,x), is a limit cardinal.
No actual source of this hypothesis is assumed here. -/
noncomputable def RelativeFirstLimitColumn (S P x : M.Domain) : Prop :=
  ∃ A B,∃ (s : Seed (M:=M) S x A) (t : Seed (M:=M) P x B),
    ∃ (u κ : (relativeModel Z A).Domain) (v b : (relativeModel Z B).Domain),
      (relativeModel Z A).IsOmega u ∧ (relativeModel Z A).mem u κ ∧
      (relativeModel Z A).IsLimitCardinal (kp_pair_l (ZF.modelsKP (la_model_zf_l A Z s.transitive))) κ ∧
      (relativeModel Z B).IsOmega v ∧
      (relativeModel Z B).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (la_model_zf_l B Z t.transitive))) b v ∧
      κ.val=b.val

noncomputable def RelativeSecondGraph (S D B F : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J F D B ∧
    ∀ d a,Rd_entry_d d a F → ∀ T (seed : Seed (M:=M) S d T),
      ∃ y : (relativeModel Z T).Domain,y.val=a ∧ SecondCard (la_model_zf_l T Z seed.transitive) y

theorem relative_second_graph_ordinal {S D B F : M.Domain}
    (graph : RelativeSecondGraph Z S D B F) {d a : M.Domain} (da : Rd_entry_d d a F) :
    M.IsOrdinal a ∧ ∃ t,M.mem t a := by
  obtain ⟨T,seed⟩ := seed_exists Z S d
  obtain ⟨y,eq,w,b,hw,bw,yb⟩ := graph.2 d a da T seed
  let W := la_model_zf_l T Z seed.transitive
  let e : FullMap (relativeModel Z T) M :=
    ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  have oy := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a:=y)).mp yb.1.1
  exact ⟨eq ▸ oy,b.val,eq ▸ yb.2.1⟩

theorem relative_second_enum_from_limit {w R S P D B F x : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (space : RelDegreeSpace R S D)
    (graph : RelativeSecondGraph Z S D B F)
    (column : RelativeFirstLimitColumn Z S P x) :
    ∃ e,RelEnumWitness Z w R S P F x e := by
  obtain ⟨d,degree⟩ := relative_degree Z R S x
  obtain ⟨a,_,da⟩ := graph.1.2.2 d ((space d).mpr ⟨x,xr,degree⟩)
  obtain ⟨A,C,s,t,u,κ,v,b,hu,uk,lim,hv,first,eqκ⟩ := column
  obtain ⟨T,seed⟩ := seed_exists Z S d
  obtain ⟨y,eqy,card⟩ := graph.2 d a da T seed
  let V := la_model_zf_l A Z s.transitive
  let W := la_model_zf_l C Z t.transitive
  have same := relative_degree_factor Z real xr s degree seed
  obtain ⟨j,ej,cj⟩ := second_card_same_class Z seed.transitive s.transitive
    (fun a => (same a).symm) y card
  have below := second_card_below_limit V cj hu uk lim
  have low : M.mem a b.val := by
    change M.mem j.val κ.val at below
    rw [ej,eqy,eqκ] at below
    exact below
  have ⟨oa,nz⟩ := relative_second_graph_ordinal Z graph da
  let e : FullMap (relativeModel Z C) M :=
    ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let a' : (relativeModel Z C).Domain := ⟨a,la_ordinal_l C (ZF.models_kpi_l Z) t.transitive oa⟩
  have nz' : ∃ z,(relativeModel Z C).mem z a' := by
    obtain ⟨z,za⟩ := nz
    obtain ⟨z',za',_⟩ := (e.full a' z).mp za
    exact ⟨z',za'⟩
  obtain ⟨f,ff,onto⟩ := enum_below_first_cardinal W hv first (a:=a') low nz'
  have vf : e.map v=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hv)).symm
  have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff
  have fn' : M.IsSetFunctionFromTo J f.val w a := by
    change M.IsSetFunctionFromTo J (e.map f) w (e.map a')
    rw [←vf]
    exact fn
  refine ⟨f.val,(rel_le_seed Z t).mpr f.property,d,a,degree,da,fn',?_⟩
  intro z za
  obtain ⟨z',za',eqz⟩ := (e.full a' z).mp za
  obtain ⟨i,iv,iz⟩ := onto z' za'
  exact ⟨e.map i,vf ▸ e.mem.mpr iv,eqz ▸
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i z' f).mp iz⟩

/-- Exact 7.13 endpoint for δ∞_S represented by d↦ω₂^{L(S,d)}.
Inputs are AD, full internal DC and a positive set of 7.10(2b)'s
weaker limit-cardinal columns. Output includes actual wellorder and
its strictly below-Theta order type. -/
theorem relative_second_cardinal_delta_bound {w R θ S P G : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (ordP : ∀ a,M.mem a P → M.IsOrdinal a)
    (sub : M.MemberSubset G R) (positive : RelPositive R S G)
    (columns : ∀ x,M.mem x G → RelativeFirstLimitColumn Z S P x) :
    ∃ D U B F V X Q L δ,
      RelDegreeSpace R S D ∧ RelMartin R S D U ∧ RelativeSecondGraph Z S D B F ∧
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ := by
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨U,law⟩ := relative_martin_exists Z R S D
  obtain ⟨F,B,fn,read⟩ := relative_second_cardinal_graph Z (S:=S) (D:=D)
  have graph : RelativeSecondGraph Z S D B F := ⟨fn,read⟩
  obtain ⟨V,X,Q,L,δ,proof⟩ := relative_ordinal_ultraproduct_bound Z real ad dc theta space law ordP fn
    (fun d a da => (relative_second_graph_ordinal Z graph da).1)
    (fun d a da => (relative_second_graph_ordinal Z graph da).2) sub positive
    (fun x xG => relative_second_enum_from_limit Z real (sub x xG) space graph (columns x xG))
  exact ⟨D,U,B,F,V,X,Q,L,δ,space,law,graph,proof⟩

#print axioms relative_second_enum_from_limit
#print axioms relative_second_cardinal_delta_bound
end UltimateL.HODSeat.RelativeDegree
