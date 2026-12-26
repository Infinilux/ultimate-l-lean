import UBVopenkaHartogsGraph
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- The actual reals of the factor L(S,d) are exactly d, not the
reals of the ambient model. -/
theorem vp_degree_factor_reals {w R S x d T : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (degree : RelDegree R S x d)
    (seed : Seed (M:=M) S d T) :
    let N := relativeModel Z T
    let W := la_model_zf_l T Z seed.transitive
    ∃ (v r : N.Domain),v.val=w ∧ r.val=d ∧ Baire_d (kp_pair_l (ZF.modelsKP W)) v r := by
  intro N W
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have ev : v.val=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K vw)).symm
  obtain ⟨r,br⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP W)) W vw
  obtain ⟨U,u⟩ := seed_exists Z S x
  have same := relative_degree_factor Z real xr u degree seed
  have er : r.val=d := Z.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro yr
      obtain ⟨b,bb,rfl⟩ := (e.full r y).mp yr
      have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ((br.2 b).mp bb)
      have fn' : M.IsSetFunctionFromTo J b.val w w := ev ▸ fn
      exact (degree b.val).mpr ⟨(real.2 b.val).mpr fn',
        (rel_le_seed Z u).mpr ((same b.val).mpr b.property)⟩
    · intro yd
      obtain ⟨yr,le⟩ := (degree y).mp yd
      let b : N.Domain := ⟨y,(same y).mp ((rel_le_seed Z u).mp le)⟩
      have fn : M.IsSetFunctionFromTo J (e.map b) (e.map v) (e.map v) := by
        change M.IsSetFunctionFromTo J y v.val v.val
        rw [ev]
        exact (real.2 y).mp yr
      exact e.mem.mpr ((br.2 b).mpr (function_down Z W e fn))
  exact ⟨v,r,ev,er,br⟩

/-- Exact column needed for the alternative 7.13 cutoff. This is a
consequence of the intended 7.10(2b) strong inaccessible column, not
a claim to have proved that source theorem. -/
noncomputable def VpStrongColumn (S P x d : M.Domain) : Prop :=
  ∃ T C,∃ (s : Seed (M:=M) S d T) (t : Seed (M:=M) P x C),
    ∃ (u κ : (relativeModel Z T).Domain) (v b : (relativeModel Z C).Domain),
      (relativeModel Z T).IsOmega u ∧ (relativeModel Z T).mem u κ ∧
      (relativeModel Z T).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z s.transitive))) κ ∧
      (relativeModel Z T).IsLimitCardinal (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z s.transitive))) κ ∧
      (relativeModel Z C).IsOmega v ∧
      (relativeModel Z C).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (la_model_zf_l C Z t.transitive))) b v ∧ κ.val=b.val

theorem vp_relative_cut_enumerable {w R S P D B F x : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (space : RelDegreeSpace R S D)
    (graph : VpCutGraph Z S D B F)
    (column : ∀ d,RelDegree R S x d → VpStrongColumn Z S P x d) :
    ∃ e,RelEnumWitness Z w R S P F x e := by
  obtain ⟨d,degree⟩ := relative_degree Z R S x
  obtain ⟨a,_,da⟩ := graph.1.2.2 d ((space d).mpr ⟨x,xr,degree⟩)
  obtain ⟨T,C,s,t,u,κ,v,b,hu,uk,strong,limit,hv,first,same⟩ := column d degree
  let N := relativeModel Z T
  let W := la_model_zf_l T Z s.transitive
  let L := relativeModel Z C
  let V := la_model_zf_l C Z t.transitive
  obtain ⟨y,eq,cut⟩ := graph.2 d a da T s
  obtain ⟨w',r,ew,er,br⟩ := vp_degree_factor_reals Z real xr degree s
  have rr : r=(⟨d,s.contains_right Z⟩ : N.Domain) := Subtype.ext er
  subst r
  have eu := br.1.eq_l W.1 hu
  obtain ⟨μ,mk,size⟩ := vp_payoff_small W br (fun _ h=>h) strong (eu.symm ▸ uk)
  have low := vp_hartogs_cut_below W strong limit mk size cut
  have ab : M.mem a b.val := by
    change M.mem y.val κ.val at low
    exact eq ▸ same ▸ low
  have ⟨oa,nz⟩ := vp_relative_cut_ordinal Z graph da
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let a' : L.Domain := ⟨a,la_ordinal_l C (ZF.models_kpi_l Z) t.transitive oa⟩
  have nz' : ∃ z,L.mem z a' := by
    obtain ⟨z,za⟩ := nz
    obtain ⟨z',za',_⟩ := (e.full a' z).mp za
    exact ⟨z',za'⟩
  obtain ⟨f,ff,onto⟩ := enum_below_first_cardinal V hv first (a:=a') ab nz'
  have vf : e.map v=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full V K hv)).symm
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
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1 i z' f).mp iz⟩

/-- The enlarged Hartogs-alphabet quotient still has actual order type
strictly below Θ, from the exact higher-code column and the already
proved generalized ordinal-ultraproduct theorem. -/
theorem vp_relative_hartogs_delta_bound {w R θ S P G : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (ordP : ∀ a,M.mem a P → M.IsOrdinal a)
    (sub : M.MemberSubset G R) (positive : RelPositive R S G)
    (columns : ∀ x,M.mem x G → ∀ d,RelDegree R S x d → VpStrongColumn Z S P x d) :
    ∃ D U B F V X Q L δ,
      RelDegreeSpace R S D ∧ RelMartin R S D U ∧ VpCutGraph Z S D B F ∧
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ := by
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨U,law⟩ := relative_martin_exists Z R S D
  obtain ⟨F,B,graph⟩ := vp_relative_cut_graph Z (S:=S) (D:=D)
  obtain ⟨V,X,Q,L,δ,proof⟩ := relative_ordinal_ultraproduct_bound Z real ad dc theta space law ordP graph.1
    (fun d a da=>(vp_relative_cut_ordinal Z graph da).1)
    (fun d a da=>(vp_relative_cut_ordinal Z graph da).2) sub positive
    (fun x xG=>vp_relative_cut_enumerable Z real (sub x xG) space graph (columns x xG))
  exact ⟨D,U,B,F,V,X,Q,L,δ,space,law,graph,proof⟩

#print axioms vp_degree_factor_reals
#print axioms vp_relative_cut_enumerable
#print axioms vp_relative_hartogs_delta_bound
end UltimateL.HODSeat.RelativeDegree.Vopenka
