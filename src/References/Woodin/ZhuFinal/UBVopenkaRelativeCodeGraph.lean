import UBVopenkaRelativeCodeFormula
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1000000

noncomputable def VpTraceGraph (A D B I : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J I D B ∧
    ∀ d b,Rd_entry_d d b I → ∀ y,M.mem y b ↔ M.mem y A ∧ M.mem y d

theorem vp_trace_graph_exists (A D : M.Domain) : ∃ I B,VpTraceGraph Z A D B I := by
  let φ : BinarySchema 1 := ⟨closedₛ .forallE (.iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 3)) (.mem .newest (.bound 2))))⟩
  let ρ : Env M 1 := ⟨fun _=>A,fun _=>A⟩
  have read d b : φ.denote ρ d b ↔ ∀ y,M.mem y b ↔ M.mem y A ∧ M.mem y d := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_mem_iff]; rfl
  have total d : ∃ b,φ.denote ρ d b := by
    obtainₛ b,h := ⟪y ∈ A | y ∈ d⟫
    exact ⟨b,(read d b).mpr h⟩
  have unique d a b (ha : φ.denote ρ d a) (hb : φ.denote ρ d b) : a=b :=
    Z.1.eq_of_same_members _ _ fun y => ((read d a).mp ha y).trans ((read d b).mp hb y).symm
  obtain ⟨B,cover⟩ := ZF.collection_exists_d Z φ ρ D (fun d _=>total d)
  obtain ⟨I,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ
    (source:=D) (target:=B) (fun d _=>total d) (fun d _ a b ha hb=>unique d a b ha hb)
    (fun d a dd ha=>(cover d dd).elim fun b hb=>(unique d a b ha hb.2).symm ▸ hb.1)
  exact ⟨I,B,fn,fun d b db => (read d b).mp ((law d b).mp db).2⟩

noncomputable def VpRelativeCodeGraph (S A w D B I C F : M.Domain) : Prop :=
  VpTraceGraph Z A D B I ∧ M.IsSetFunctionFromTo J F D C ∧
    ∀ d t,Rd_entry_d d t F → ∀ T (seed : Seed (M:=M) S d T),
      ∃ (v b y : (relativeModel Z T).Domain),v.val=w ∧ Rd_entry_d d b.val I ∧ y.val=t ∧
        VpCodeAt (la_model_zf_l T Z seed.transitive) ⟨S,seed.contains_left Z⟩ b v y

/-- True internal family of canonical packed ordinal codes on every
relative degree. Empty traces get one explicitly empty code. The
formula and all payload reals are the same original ones. -/
theorem vp_relative_code_graph {S A w R D : M.Domain}
    (space : RelDegreeSpace R S D) (real : Baire_d J w R) (sub : M.MemberSubset A R)
    (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔ Formula.satisfies
      (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ I B F C,VpRelativeCodeGraph Z S A w D B I C F := by
  obtain ⟨I,B,trace⟩ := vp_trace_graph_exists Z A D
  let ψ : BinarySchema 3 := ⟨closedₛ[⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      vp_rel_codeat_closed _ _ _ _ _ rfl rfl rfl rfl rfl⟩]
    .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (vp_rel_codeat_m (.bound 3) (.bound 2) .newest (.bound 5) (.bound 1)))⟩
  let ρ : Env M 3 := ⟨fun i=>[S,I,w].get i,fun _=>S⟩
  have read d c {T : M.Domain} (seed : Seed (M:=M) S d T)
      (v b : (relativeModel Z T).Domain) (ev : v.val=w) (db : Rd_entry_d d b.val I) :
      ψ.denote ρ d c ↔ ∃ y : (relativeModel Z T).Domain,y.val=c ∧
        VpCodeAt (la_model_zf_l T Z seed.transitive) ⟨S,seed.contains_left Z⟩ b v y := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    constructor
    · rintro ⟨b',db',h⟩
      have eq := trace.1.1.2 d b' b.val db' db
      subst b'
      exact (vp_rel_codeat_read Z (((ρ.push d).push c).push b.val) (.bound 3) (.bound 2)
        .newest (.bound 5) (.bound 1) seed b v rfl ev).mp h
    · intro h
      exact ⟨b.val,db,(vp_rel_codeat_read Z (((ρ.push d).push c).push b.val) (.bound 3) (.bound 2)
        .newest (.bound 5) (.bound 1) seed b v rfl ev).mpr h⟩
  have payload d (dd : M.mem d D) {T : M.Domain} (seed : Seed (M:=M) S d T) :
      ∃ (v b : (relativeModel Z T).Domain),v.val=w ∧ Rd_entry_d d b.val I ∧
        ∃ c : (relativeModel Z T).Domain,
          VpCodeAt (la_model_zf_l T Z seed.transitive) ⟨S,seed.contains_left Z⟩ b v c := by
    let N := relativeModel Z T
    let W := la_model_zf_l T Z seed.transitive
    obtain ⟨x,xr,degree⟩ := (space d).mp dd
    obtain ⟨s,v,r,b,es,ev,er,br,bs,bt,bp⟩ := vp_local_payoff Z real sub xr degree seed φ closed pay
    obtain ⟨p,_,dp⟩ := trace.1.2.2 d dd
    have same : p=b.val := Z.1.eq_of_same_members _ _ fun y => (trace.2 d p dp y).trans (bt y).symm
    have db : Rd_entry_d d b.val I := same ▸ dp
    let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
    have so α (ha : N.mem α s) : N.IsOrdinal α :=
      (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (ss α.val (es ▸ ha))
    obtain ⟨c,cc⟩ := vp_code_at_exists W br bs so φ closed bp
    have eq : s=(⟨S,seed.contains_left Z⟩ : N.Domain) := Subtype.ext es
    exact ⟨v,b,ev,db,c,eq ▸ cc⟩
  have total d (dd : M.mem d D) : ∃ c,ψ.denote ρ d c := by
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨v,b,ev,db,c,cc⟩ := payload d dd seed
    exact ⟨c.val,(read d c.val seed v b ev db).mpr ⟨c,rfl,cc⟩⟩
  have unique d (dd : M.mem d D) a b (ha : ψ.denote ρ d a) (hb : ψ.denote ρ d b) : a=b := by
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨v,r,ev,dr,_⟩ := payload d dd seed
    obtain ⟨x,xa,hx⟩ := (read d a seed v r ev dr).mp ha
    obtain ⟨y,yb,hy⟩ := (read d b seed v r ev dr).mp hb
    exact xa.symm.trans ((congrArg (fun x : (relativeModel Z T).Domain=>x.val)
      (vp_code_at_unique (la_model_zf_l T Z seed.transitive) hx hy)).trans yb)
  obtain ⟨C,cover⟩ := ZF.collection_exists_d Z ψ ρ D total
  obtain ⟨F,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote Z J ψ ρ
    (source:=D) (target:=C) total unique
    (fun d a dd ha=>(cover d dd).elim fun b hb=>(unique d dd a b ha hb.2).symm ▸ hb.1)
  refine ⟨I,B,F,C,trace,fn,?_⟩
  intro d c dc T seed
  obtain ⟨v,b,ev,db,_⟩ := payload d (fn.input_mem_of_pairMember dc) seed
  obtain ⟨y,ey,cc⟩ := (read d c seed v b ev db).mp ((law d c).mp dc).2
  exact ⟨v,b,y,ev,db,ey,cc⟩

#print axioms vp_trace_graph_exists
#print axioms vp_relative_code_graph
end UltimateL.HODSeat.RelativeDegree.Vopenka
