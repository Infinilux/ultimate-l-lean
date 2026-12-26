import UBScaleNormValue
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
theorem prefix_full_restrict {n Λ f g p q : M.Domain}
    (on : M.IsOrdinal n) (fp : M.IsRestrictionOf I p f n) (gq : M.IsRestrictionOf I q g n) :
    LexPrefixLE n Λ f g ↔ LexPrefixLE n Λ p q := by
  have pf : PrefixAgreement n Λ p f := fun i hi a _ ia=>((fp.2 i a).mp ia).2
  have fq : PrefixAgreement n Λ f p := fun i hi a _ ia=>(fp.2 i a).mpr ⟨hi,ia⟩
  have gq' : PrefixAgreement n Λ g q := fun i hi a _ ia=>(gq.2 i a).mpr ⟨hi,ia⟩
  have qg : PrefixAgreement n Λ q g := fun i hi a _ ia=>((gq.2 i a).mp ia).2
  exact ⟨lex_prefix_le_transfer on pf fq gq',lex_prefix_le_transfer on fq pf qg⟩

include Z in
theorem norm_values_read {w Λ Y F T n x y a b : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ) (nw : M.mem n w)
    (pair : M.IsCartesianProduct I Y w Λ)
    (px : NormValue Z w Λ Y F T n x a) (qy : NormValue Z w Λ Y F T n y b) :
    ScaleComparison Z w Λ Y F T n x y ↔ a=b ∨ M.mem a b := by
  obtain ⟨X,R,J,lx,f,p,fr,lb,rf,cf,pa⟩ := px
  obtain ⟨X',R',J',ly,g,q,fr',lc,rg,cg,qb⟩ := qy
  obtain ⟨rfl,rfl,rfl⟩ := prefix_frame_unique Z fr fr'
  have read : ScaleComparison Z w Λ Y F T n x y ↔ LexPrefixLE n Λ f g := by
    constructor
    · rintro ⟨_,b,c,f',g',lb',lc',rf',rg',cmp⟩
      obtain rfl := gh_chart_leftmost_unique Z hw oΛ pair lb lb'
      obtain rfl := gh_chart_leftmost_unique Z hw oΛ pair lc lc'
      obtain rfl := right_projection_unique Z rf rf'
      obtain rfl := right_projection_unique Z rg rg'
      exact cmp
    · exact fun cmp=>⟨nw,lx,ly,f,g,lb,lc,rf,rg,cmp⟩
  exact read.trans ((prefix_full_restrict Z ((hw.isOrdinal K).mem nw) cf cg).trans (prefix_rank_read Z fr pa qb))

include Z in
theorem norm_equal_prefix {w Λ Y F T n x y a b f g : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ) (pair : M.IsCartesianProduct I Y w Λ)
    (px : NormValue Z w Λ Y F T n x a) (qy : NormValue Z w Λ Y F T n y b)
    (fx : LeastRight Z w Λ Y F T x f) (gy : LeastRight Z w Λ Y F T y g) :
    a=b ↔ PrefixAgreement n Λ f g := by
  obtain ⟨X,R,J,lx,f',p,fr,lb,rf,cf,pa⟩ := px
  obtain ⟨X',R',J',ly,g',q,fr',lc,rg,cg,qb⟩ := qy
  obtain ⟨rfl,rfl,rfl⟩ := prefix_frame_unique Z fr fr'
  obtain ⟨bx,lbx,rbx⟩ := fx
  obtain ⟨byr,lby,rby⟩ := gy
  obtain rfl := gh_chart_leftmost_unique Z hw oΛ pair lb lbx
  obtain rfl := gh_chart_leftmost_unique Z hw oΛ pair lc lby
  obtain rfl := right_projection_unique Z rf rbx
  obtain rfl := right_projection_unique Z rg rby
  constructor
  · intro eq
    have inj := fr.2.2.2.isSetInjective Z I fr.2.2.1
    have pq := inj p q a pa (eq.symm ▸ qb)
    intro i in' v vΛ iv
    exact ((cg.2 i v).mp (pq ▸ (cf.2 i v).mpr ⟨in',iv⟩)).2
  · intro ag
    have pX := (fr.2.2.2.2.1 p).mpr ⟨a,pa⟩
    have qX := (fr.2.2.2.2.1 q).mpr ⟨b,qb⟩
    have pf := fn0_of_function_l K ((fr.1 p).mp pX)
    have qf := fn0_of_function_l K ((fr.1 q).mp qX)
    have pq := agreement_on_domain_eq Z pf qf (fun i hi v vΛ iv=>
      (cg.2 i v).mpr ⟨hi,ag i hi v vΛ ((cf.2 i v).mp iv).2⟩)
    exact fr.2.2.2.1.2 p a b pa (pq.symm ▸ qb)

set_predicate IndexedNorm / indexedNorm_m (w Λ Y F T u a) in M using Z, Z.1, I :=
  ⟪∃ n x, kpair0_sat_l(u,n,x) ∧ NormValue(w,Λ,Y,F,T,n,x,a)⟫

set_option maxHeartbeats 3500000 in
include Z in
/-- One ACTUAL ordinal-valued function on omega × B for the entire
scale, not a family of metatheoretic selections. All values are
collected internally, bounded by a common ordinal and uniquely
assembled by first-order Replacement. -/
theorem actual_norm_graph {w Λ Y F T B : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (pair : M.IsCartesianProduct I Y w Λ) (fs : Fseq_space_d I w Y F)
    (readB : ∀ x, M.mem x B → Tp_projection_d I w w Y F T x) :
    ∃ D η G, M.IsCartesianProduct I D w B ∧ M.IsOrdinal η ∧
      M.IsSetFunctionFromTo I G D η ∧
      ∀ u a, Rd_entry_d u a G ↔ M.mem u D ∧ IndexedNorm Z w Λ Y F T u a := by
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I w B
  have total u (hu : M.mem u D) : ∃ a, IndexedNorm Z w Λ Y F T u a := by
    obtain ⟨n,nw,x,xB,kp⟩ := (prod u).mp hu
    obtain ⟨a,nv⟩ := norm_value_exists Z hw oΛ nw pair fs (readB x xB)
    exact ⟨a,n,x,kp,nv⟩
  have unique u a b (p : IndexedNorm Z w Λ Y F T u a) (q : IndexedNorm Z w Λ Y F T u b) : a=b := by
    obtain ⟨n,x,kp,na⟩ := p
    obtain ⟨n',x',kp',nb⟩ := q
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M kp kp'
    exact norm_value_unique Z hw oΛ pair na nb
  have ordinal u a (p : IndexedNorm Z w Λ Y F T u a) : M.IsOrdinal a :=
    p.elim fun n h=>h.elim fun x h=>norm_value_ordinal Z h.2
  let φ : BinarySchema 5 := ⟨closedₛ indexedNorm_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i=>[T,F,Y,Λ,w].get i,fun _=>w⟩
  have read u a : φ.denote ρ u a ↔ IndexedNorm Z w Λ Y F T u a := by
    exact indexedNorm_sat_l Z ((ρ.push u).push a) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨V,coll⟩ := ZF.collection_exists_d Z φ ρ D (fun u hu=>(total u hu).imp (fun _ h=>(read ..).mpr h))
  obtain ⟨U,tr,vu⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) V
  obtain ⟨η,oη,part⟩ := KP.ordinal_part_l K tr
  have bound u a (hu : M.mem u D) (p : IndexedNorm Z w Λ Y F T u a) : M.mem a η := by
    obtain ⟨b,bV,q⟩ := coll u hu
    obtain rfl := unique u a b p ((read u b).mp q)
    exact (part a).mpr ⟨tr V vu a bV,ordinal u a p⟩
  obtainₛ (point) G,gf,readG := ⟪u ∈ D ↦ a ∈ η | IndexedNorm(w,Λ,Y,F,T,u,a)⟫ using I
  exact ⟨D,η,G,prod,oη,gf,readG⟩

#print axioms norm_values_read
#print axioms norm_equal_prefix
#print axioms actual_norm_graph
end UltimateL.HODSeat.UBScaleSource
