import UltimateL_WoodinSteelClosedPool
import UltimateL_WoodinSteelPositiveSeedRows

/-! The tree and the height budget share one predicate at a closed
window. Its tree is the twice-tagged section (ω,(s,v)), not the
untagged predicate. Read the entire moved section, including seeds not in
the image of the embedding. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem steel_tree_tag_section_image {w X A Y B i D D' E E' s s' : M.Domain}
    (hw : M.IsOmega w) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (emb : Spred_emb_d I w X A Y B i)
    (iw : Rd_entry_d w w i) (is₀ : Rd_entry_d s s' i) (iD : Rd_entry_d D D' i) (iE : Rd_entry_d E E' i)
    (trace : ∀ v, M.mem v E ↔ M.mem v D ∧ Wd_budget_d A w s v) :
    ∀ v, M.mem v E' ↔ M.mem v D' ∧ Wd_budget_d B w s' v := by
  obtain ⟨c,R,d,S,hx,hy,j⟩ := emb
  let C₀ := smdl_structure_l I (R:=R) hx.1.2.1
  let C₁ := smdl_structure_l I (R:=S) hy.1.2.1
  let Ω₀ : C₀.Domain := ⟨w,j.1.1.input_mem_of_pairMember iw⟩
  let Ω₁ : C₁.Domain := ⟨w,j.1.1.output_mem_of_pairMember iw⟩
  let s₀ : C₀.Domain := ⟨s,j.1.1.input_mem_of_pairMember is₀⟩
  let s₁ : C₁.Domain := ⟨s',j.1.1.output_mem_of_pairMember is₀⟩
  let D₀ : C₀.Domain := ⟨D,j.1.1.input_mem_of_pairMember iD⟩
  let D₁ : C₁.Domain := ⟨D',j.1.1.output_mem_of_pairMember iD⟩
  let E₀ : C₀.Domain := ⟨E,j.1.1.input_mem_of_pairMember iE⟩
  let E₁ : C₁.Domain := ⟨E',j.1.1.output_mem_of_pairMember iE⟩
  let φ : Formula 1 4 := .forallE (.iff
    (.conj (.mem .newest (.bound 1)) (.neg (.mem (.bound 1) .newest)))
    (.conj (.conj (.mem .newest (.bound 2)) (.neg (.mem (.bound 2) .newest)))
      (wd_budget_m (.bound 3) (.bound 4) .newest)))
  have move := smap_source_l I Z hw hx.1 hy.1 j φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    ⟨Fin.cases E₀ (Fin.cases D₀ (Fin.cases Ω₀ (fun _ => s₀))),fun _ => Ω₀⟩
    ⟨Fin.cases E₁ (Fin.cases D₁ (Fin.cases Ω₁ (fun _ => s₁))),fun _ => Ω₁⟩
    (Fin.cases iE (Fin.cases iD (Fin.cases iw (fun _ => is₀))))
  simp only [schema_read,φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,
    wd_budget_sat_l Z tx hx,wd_budget_sat_l Z ty hy] at move
  have read (v : C₀.Domain) := (spred_mem_l I (ZF.modelsKP Z) hx v.property E₀.property).trans
    ((trace v.val).trans (and_congr_left fun _ => (spred_mem_l I (ZF.modelsKP Z) hx v.property D₀.property).symm))
  have out := move.mp read
  intro v
  constructor
  · intro ve
    let t : C₁.Domain := ⟨v,ty E' E₁.property v ve⟩
    obtain ⟨x,tag⟩ := (out t).mp ((spred_mem_l I (ZF.modelsKP Z) hy t.property E₁.property).mpr ve)
    exact ⟨(spred_mem_l I (ZF.modelsKP Z) hy t.property D₁.property).mp x,tag⟩
  · rintro ⟨vd,tag⟩
    let t : C₁.Domain := ⟨v,ty D' D₁.property v vd⟩
    exact (spred_mem_l I (ZF.modelsKP Z) hy t.property E₁.property).mp
      ((out t).mpr ⟨(spred_mem_l I (ZF.modelsKP Z) hy t.property D₁.property).mpr vd,tag⟩)

include Z in
theorem steel_tagged_positive_section {w δ X A Y B i κ k H S F n s a U : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (emb : Spred_emb_d I w X A Y B i) (tr : M.TransitiveSet Y)
    (crit : Wd_crit_d I X i κ k) (Hk : M.MemberSubset H k)
    (space : Fseq_space_d I w H S) (sY : M.MemberSubset S Y) (family : Es_family_d I i κ H S F)
    (nw : M.mem n w) (fs : Fn0_d n w s) (fa : Fn0_d n H a)
    (aU : Rd_entry_d a U F) (hit : Wd_budget_d B w s a) :
    ∃ D E, Rq_words_d n κ D ∧ M.mem E U ∧ ∀ v, M.mem v E ↔ M.mem v D ∧ Wd_budget_d A w s v := by
  let hZF := Z
  let K := ZF.modelsKP Z
  let tx := v_transitive_l I rank
  have wκ := ed_critical_omega_l I Z hw emb tx tr crit
  have nκ := crit.ordinal.transitive w wκ n nw
  have smap : M.IsSetFunctionFromTo I i X Y := by obtain ⟨_,_,_,_,_,_,v⟩ := emb; exact v.1.1
  have fixed := ed_small_function_fixed_l I Z hw rank lim emb tr crit nκ wκ fs
  obtain ⟨_,m,D,fm,wd,filter⟩ := (family.2.2 a U).mp aU
  have mn := fm.domain_eq_l Z.1 fa
  subst m
  have dX := ZF.v_function_space_mem_l I Z rank lim crit.source (crit.ordinal.transitive n nκ)
    ((rq_words_l Z).mp wd)
  obtainₛ E,sec := ⟪v ∈ D | ∃ p ∈ A, ∃ q, kpair0_sat_l(p,w,q) ∧ kpair0_sat_l(q,s,v)⟫
  have read v : M.mem v E ↔ M.mem v D ∧ Wd_budget_d A w s v := (sec v).trans
    (and_congr_right fun _ => ⟨fun ⟨p,pa,q,z,z'⟩ => ⟨p,q,pa,z,z'⟩,fun ⟨p,q,pa,z,z'⟩ => ⟨p,pa,q,z,z'⟩⟩)
  have eD : M.MemberSubset E D := fun v ve => ((read v).mp ve).1
  obtain ⟨D',_,iD⟩ := smap.2.2 D dX
  obtain ⟨E',_,iE⟩ := smap.2.2 E (v_subset_mem_l I rank dX eD)
  have ad := es_seed_l I Z hw emb tx tr (crit.fixed n nκ) crit.image iD wd Hk
    (sY a ((space a).mpr ⟨n,nw,fn0_function_l K fa⟩)) fa
  have moved := steel_tree_tag_section_image Z hw tx tr emb (crit.fixed w wκ) fixed iD iE read
  exact ⟨D,E,wd,(ed_filter_member_l I smap.1 filter eD iE).mpr ((moved a).mpr ⟨ad,hit⟩),read⟩

private theorem tagged_zip_into {n D₀ R P Q s v b : M.Domain}
    (cart : M.IsCartesianProduct I Q R P) (fs : Fn0_d n R s) (fv : Fn0_d n P v)
    (fb : Fn0_d n D₀ b) (zz : Td_zip_d s v b) : Fn0_d n Q b := by
  obtain ⟨b',fb',zz'⟩ := td_zip_exists_l Z cart fs fv
  have eq := (fn0_function_l (ZF.modelsKP Z) fb).1.1.eq_of_pairMember_iff Z.1
    (fn0_function_l (ZF.modelsKP Z) fb').1.1 (fun i p => (zz i p).trans (zz' i p).symm)
  exact eq.symm ▸ fb'

include Z in
/-- Actual tagged membership is equivalent to an ordinary finite node on
any covered support. No branch-real or indicator sequence enters. -/
theorem steel_covered_tree_node {w δ κ L X R A V Y S B i κ' H Q QH T n s a : M.Domain}
    (hw : M.IsOmega w) (rL : V_d I L V) (limL : M.IsLimitOrdinal L)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (tags : ∀ r p, M.mem r V → KPair_d M r w p →
      (M.mem r B ↔ ColumnNode (M:=M) w δ Q T p))
    (wH : M.mem w H) (HL : M.mem H L) (Hδ : M.MemberSubset H δ)
    (upper : M.IsCartesianProduct I Q w δ) (lower : M.IsCartesianProduct I QH w H)
    (nw : M.mem n w) (fs : Fn0_d n w s) (fa : Fn0_d n H a) :
    (Wd_budget_d A w s a ↔ Wd_budget_d B w s a) ∧
    (Wd_budget_d B w s a ↔ ∃ b, M.mem b T ∧ Fn0_d n QH b ∧ Td_zip_d s a b) := by
  let K := ZF.modelsKP Z
  obtain ⟨D,words⟩ := ZF.exists_functionSpace Z I n H
  obtain ⟨W,reals⟩ := ZF.exists_functionSpace Z I n w
  have wL := limL.1.transitive H HL w wH
  have wV := ZF.v_ordinal_mem_l I Z rL wL
  have hV := ZF.v_ordinal_mem_l I Z rL HL
  have nH := (limL.1.mem HL).transitive w wH n nw
  have aV := v_transitive_l I rL D
    (ZF.v_function_space_mem_l I Z rL limL hV ((limL.1.mem HL).transitive.memberSubset nH) words)
    a ((words a).mpr (fn0_function_l K fa))
  have sV := v_transitive_l I rL W
    (ZF.v_function_space_mem_l I Z rL limL wV ((hw.isOrdinal K).transitive.memberSubset nw) reals)
    s ((reals s).mpr (fn0_function_l K fs))
  obtain ⟨p,pr⟩ := I.total s a
  obtain ⟨r,tag⟩ := I.total w p
  have rV := ZF.v_kpair_mem_l Z limL rL wV (ZF.v_kpair_mem_l Z limL rL sV aV pr) tag
  have aTag := wd_budget_code_l Z.1 tag pr A
  have bTag := wd_budget_code_l Z.1 tag pr B
  refine ⟨aTag.trans ((strong.agreement r rV).trans bTag.symm),bTag.trans ((tags r p rV tag).trans ?_)⟩
  constructor
  · rintro ⟨m,_,s',a',fs',_,pair,b,bt,fb,zip⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pair
    have eq := fs'.domain_eq_l Z.1 fs
    subst m
    exact ⟨b,bt,tagged_zip_into Z lower fs fa fb zip,zip⟩
  · rintro ⟨b,bt,fb,zip⟩
    have fa' := fa.mono_target_l Hδ
    exact ⟨n,nw,s,a,fs,fa',pr,b,bt,tagged_zip_into Z upper fs fa' fb zip,zip⟩

include Z in
/-- A single finite ordinary positive node supplies actual measure-one
concentration for its original κ-cut. Both the budget tag and the
pointwise agreement of the Woodin window are consumed here. -/
theorem steel_ordinary_node_concentrates {w δ κ L X R A V Y S B i κ' H Q QH Qκ T Tκ n s a U D F : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (rL : V_d I L V) (limL : M.IsLimitOrdinal L) (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (tags : ∀ r p, M.mem r V → KPair_d M r w p →
      (M.mem r B ↔ ColumnNode (M:=M) w δ Q T p))
    (wH : M.mem w H) (HL : M.mem H L) (Lδ : M.mem L δ) (κL : M.mem κ L)
    (upper : M.IsCartesianProduct I Q w δ) (lower : M.IsCartesianProduct I QH w H)
    (small : M.IsCartesianProduct I Qκ w κ)
    (cut : ∀ m b, M.mem m w → Fn0_d m Qκ b → (M.mem b Tκ ↔ M.mem b T))
    (space : Fseq_space_d I w H D) (sub : M.MemberSubset D Y) (family : Es_family_d I i κ H D F)
    (nw : M.mem n w) (fs : Fn0_d n w s) (fa : Fn0_d n H a) (aU : Rd_entry_d a U F)
    (hit : ∃ b, M.mem b T ∧ Fn0_d n QH b ∧ Td_zip_d s a b) :
    ∃ X₀ E, Rq_words_d n κ X₀ ∧ M.mem E U ∧
      ∀ v, M.mem v E ↔ M.mem v X₀ ∧ ∃ b, M.mem b Tκ ∧ Fn0_d n Qκ b ∧ Td_zip_d s v b := by
  have Hδ := lim.1.transitive.memberSubset (lim.1.transitive L Lδ H HL)
  have Hk : M.MemberSubset H κ' := fun v vh => strong.above v (limL.1.transitive H HL v vh)
  have wκ := ed_critical_omega_l I Z hw strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  have h := (steel_covered_tree_node Z hw rL limL strong tags wH HL Hδ upper lower nw fs fa).2.mpr hit
  obtain ⟨X₀,E,xx,eu,read⟩ := steel_tagged_positive_section Z hw rank lim strong.embedding strong.transitive
    strong.critical Hk space sub family nw fs fa aU h
  refine ⟨X₀,E,xx,eu,fun v => (read v).trans (and_congr_right fun vx => ?_)⟩
  have κδ := lim.1.transitive.memberSubset (lim.1.transitive L Lδ κ κL)
  have h' := steel_covered_tree_node Z hw rL limL strong tags wκ κL κδ upper small nw fs ((xx v).mp vx)
  exact h'.1.trans (h'.2.trans (exists_congr fun b => ⟨fun ⟨bt,fb,z⟩ => ⟨(cut n b nw fb).mpr bt,fb,z⟩,
    fun ⟨bt,fb,z⟩ => ⟨(cut n b nw fb).mp bt,fb,z⟩⟩))

#print axioms steel_ordinary_node_concentrates
#print axioms steel_tree_tag_section_image
#print axioms steel_tagged_positive_section
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
