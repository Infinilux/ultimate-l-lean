import UBRelativePositiveGame
import UltimateL_WoodinRemarkGame
import YesMetaZFC.SetTheory.InnerModel.HOD.Schemas
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

theorem relative_degree_in_pair_hod {w R S x T : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (seed : Seed (M:=M) S x T) :
    ∃ p,KPair_d M p S x ∧ ∀ y,La_d T y → Ob_d p y := by
  obtain ⟨p,pair⟩ := J.total S x
  let ρ : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  let φ : UnarySchema 1 := ⟨closedₛ .existsE (kpair0_m (.bound 2) (.bound 1) .newest)⟩
  let ψ : UnarySchema 1 := ⟨closedₛ .existsE (kpair0_m (.bound 2) .newest (.bound 1))⟩
  have sOD : Ob_d p S := by
    apply ob_closed_l Z p φ ρ (fun _ => ob_parameter_l Z p)
    intro y
    have read : φ.denote ρ y ↔ ∃ a,KPair_d M p y a := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
    exact read.trans ⟨fun ⟨a,h⟩ => (J.injective h pair).1,
      fun eq => ⟨x,eq.symm ▸ pair⟩⟩
  have xOD : Ob_d p x := by
    apply ob_closed_l Z p ψ ρ (fun _ => ob_parameter_l Z p)
    intro y
    have read : ψ.denote ρ y ↔ ∃ a,KPair_d M p a y := by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
    exact read.trans ⟨fun ⟨a,h⟩ => (J.injective h pair).2,
      fun eq => ⟨S,eq.symm ▸ pair⟩⟩
  have so : Hb_d p S := ha_of_members_l Z (oa_bracket_l.mpr sOD)
    (fun a as => ha_ordinal_l Z false p (ord a as))
  have xo : Hb_d p x := by
    apply ha_of_members_l Z (oa_bracket_l.mpr xOD)
    intro a ax
    obtain ⟨i,iw,j,jw,code⟩ := (fn0_of_function_l K ((real.2 x).mp xr)).1 a ax
    exact ha_kpair_l Z (ha_ordinal_l Z false p ((real.1.isOrdinal K).mem iw))
      (ha_ordinal_l Z false p ((real.1.isOrdinal K).mem jw)) code
  let H := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  let im : Im_d (M:=M) (N:=H) e.map := ⟨e.inj,e.full,fun α oa => ⟨⟨α,ha_ordinal_l Z false p oa⟩,rfl⟩⟩
  let S' : H.Domain := ⟨S,so⟩
  let x' : H.Domain := ⟨x,xo⟩
  obtain ⟨U,u⟩ := seed_exists W S' x'
  have eq := seed.unique Z (u.image Z W im)
  refine ⟨p,pair,fun y hy => ?_⟩
  obtain ⟨b,_,eqy⟩ := relative_member (ZF.models_kpi_l Z) (ZF.models_kpi_l W)
    (ZF.models_kpi_l Z) (FullMap.identity M) e (fun α oa => by
      let c : H.Domain := ⟨α,ha_ordinal_l Z false p oa⟩
      exact ⟨c,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a:=c)).mpr oa,rfl⟩)
    eq hy
  have eqb : b.val=y := eqy.symm
  exact eqb ▸ oa_bracket_l.mp (ha_oa_l b.property)


set_predicate RelEnumWitness / relEnumWitness_m (w R S T F x e) in M using J,Z.1 :=
  ⟪RelLe(T,e,x) ∧ ∃ d a,RelDegree(R,S,x,d) ∧ rd_entry0_sat_l(d,a,F) ∧
    Formula.satisfies_isFunctionFromTo_iff(e,w,a) ∧
    ∀ y ∈ a, ∃ n ∈ w, rd_entry0_sat_l(n,y,e)⟫

/-- On any actual set G of real inputs admitting local enumerations,
assemble a single actual enumeration graph. The parameter is x itself
and not a selected S-degree representative; canonical OD selection is
legal for these inputs. -/
theorem relative_uniform_enumeration {w R S T F G : M.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a T → M.IsOrdinal a)
    (sub : M.MemberSubset G R)
    (loc : ∀ x,M.mem x G → ∃ e,RelEnumWitness Z w R S T F x e) :
    ∃ E Y,M.IsSetFunctionFromTo J E G Y ∧
      ∀ x e,Rd_entry_d x e E → RelEnumWitness Z w R S T F x e := by
  let ρ : Env M 5 := ⟨fun i => [w,R,S,T,F].get i,fun _ => R⟩
  let φ : BinarySchema 5 := ⟨closedₛ relEnumWitness_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  have read x e : φ.denote ρ x e ↔ RelEnumWitness Z w R S T F x e := by
    simp only [φ, schema_eval,relEnumWitness_sat_l Z Z]
    rfl
  obtain ⟨Y,cover⟩ := ZF.collection_exists_d Z φ ρ G (fun x xG => (loc x xG).imp fun e h => (read x e).mpr h)
  obtainₛ C,un := ⟪G ∪ Y⟫
  obtainₛ P,_rel,rel := ⟪x,e ∈ C | RelEnumWitness(w,R,S,T,F,x,e)⟫ using J
  obtain ⟨E,fn,good⟩ := degree_od_uniformize Z (S:=T) (D:=G) (Y:=Y) (P:=P) fun x xG => by
    obtain ⟨e,eY,h⟩ := cover x xG
    have law := (read x e).mp h
    obtain ⟨A,seed⟩ := seed_exists Z T x
    obtain ⟨p,pair,od⟩ := relative_degree_in_pair_hod Z real (sub x xG) ord seed
    exact ⟨e,eY,(rel x e).mpr ⟨(un x).mpr (.inl xG),(un e).mpr (.inr eY),law⟩,
      p,pair,od e ((rel_le_seed Z seed).mp law.1)⟩
  exact ⟨E,Y,fn,fun x e edge => ((rel x e).mp (good x e edge)).2.2⟩

#print axioms relative_uniform_enumeration
end UltimateL.HODSeat.RelativeDegree
