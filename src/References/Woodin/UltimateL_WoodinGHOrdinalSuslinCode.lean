import UltimateL_FMW
import UltimateL_WoodinGHOrdinalTreeTrace
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalCode

/-! An ordinal code for an arbitrary Suslin tree, in **ZF**. Choose the
enumeration of all finite words once, in the ordinary constructible
universe; individual trees need not be constructible. Their index sets
then recover the trees even in smaller models lacking choice.

Source: Steel, *The Derived Model Theorem*, proof of Theorem 6.1,
especially the Suslin-to-infinity-Borel step. This file supplies the
ordinal-parameter reading step, not the derived model theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- One constructible dictionary for the complete word space. It can
therefore be shared by arbitrarily many trees on the given alphabet. -/
theorem gh_constructible_word_dictionary {w α Q F : M.Domain} (hw : M.IsOmega w)
    (oa : M.IsOrdinal α) (prod : M.IsCartesianProduct I Q w α)
    (fs : Fseq_space_d I w Q F) :
    L_d Q ∧ L_d F ∧ ∃ τ h, M.IsOrdinal τ ∧ L_d h ∧
      M.IsSetBijectionFromTo I h τ F := by
  let L := l_model_l (ZF.models_kpi_l Z)
  let W := l_model_zf_l Z
  let k := ZF.modelsKP W
  let e : FullMap L M :=
    ⟨Subtype.val, fun _ _ eq => Subtype.ext eq, fun x y =>
      ⟨fun hy => ⟨⟨y,l_transitive_l (ZF.models_kpi_l Z) x.property hy⟩,hy,rfl⟩,
       fun ⟨_,hy,eq⟩ => eq ▸ hy⟩⟩
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W
  obtain rfl : w=e.map w₀ := hw.eq_l Z.1
    (image_omega_kp_l e.map e.inj e.full W K hw₀)
  let a : L.Domain := ⟨α,l_ordinal_l (ZF.models_kpi_l Z) oa⟩
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W (kp_pair_l k) w₀ a
  have pq : M.IsCartesianProduct I (e.map q) (e.map w₀) α :=
    image_product_l e.map e.inj e.full hq
  obtain rfl : Q = e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (pq i).symm
  obtain ⟨f,hf⟩ := ZF.fseq_space_exists_l (kp_pair_l k) W hw₀ q
  have sf := image_fseq_l W Z e.map e.inj e.full hw₀ hw hf
  obtain rfl : F = e.map f := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (sf i).symm
  obtain ⟨τ,ct,h,bij⟩ := ZFC.cardinal_rep_l (kp_pair_l k) (l_model_zfc_l Z) f
  exact ⟨q.property,f.property,e.map τ,e.map h,
    (KP.kp_ord_image_l k K e.map e.inj e.full).mp ct.1,h.property,
    KP.kp_bijection_image_l k K e.map e.inj e.full bij⟩

/-- The indices of exactly the nodes of T. Recovering T only uses bounded
separation from the same index set, not a new choice of enumeration. -/
theorem gh_tree_index_set {τ h F T : M.Domain}
    (lf : L_d F) (lh : L_d h) (bij : M.IsSetBijectionFromTo I h τ F)
    (sub : M.MemberSubset T F) :
    ∃ C, M.MemberSubset C τ ∧
      (∀ s, M.mem s T ↔ M.mem s F ∧ ∃ i, M.mem i C ∧ Rd_entry_d i s h) ∧
      ∀ S, M.TransitiveSet S → La_d S C → La_d S T := by
  obtainₛ C,ci := ⟪i ∈ τ | ∃ s ∈ T, rd_entry0_sat_l(i,s,h)⟫
  have rd s : M.mem s T ↔ M.mem s F ∧ ∃ i, M.mem i C ∧ Rd_entry_d i s h := by
    constructor
    · intro st
      obtain ⟨i,it,is'⟩ := bij.2 s (sub s st)
      exact ⟨sub s st,i,(ci i).mpr ⟨it,s,st,is'⟩,is'⟩
    · rintro ⟨_,i,ic,is'⟩
      obtain ⟨_,u,ut,iu⟩ := (ci i).mp ic
      exact bij.1.1.1.2 i u s iu is' ▸ ut
  refine ⟨C,fun i ic => ((ci i).mp ic).1,rd,?_⟩
  intro S tr cs
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => h), fun _ => C⟩
  have test s : ψ.toUnarySchema.denote ρ s ↔ ∃ i, M.mem i C ∧ Rd_entry_d i s h := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨U,us,cut⟩ := la_separation_l S (ZF.models_kpi_l Z) tr ψ ρ
    (Fin.cases cs (fun _ => la_of_l_l Z tr lh)) (la_of_l_l Z tr lf)
  have eq := Z.1.eq_of_same_members U T fun s => (cut s).trans ((and_congr_right
    (fun _ => test s)).trans (rd s).symm)
  exact eq ▸ us

#print axioms gh_constructible_word_dictionary
#print axioms gh_tree_index_set

/-- The test is first order, fixed independently of T, the payoff and x.
In particular, it does not use the branch or the original tree as a
parameter. The dictionary and word space are constructible. -/
set_predicate GhSuslinCodeHit / ghSuslinCodeHit_m (w Q F h C x) in M using Z.1 :=
  ⟪∃ T b, (∀ s, s ∈ T ↔ s ∈ F ∧ ∃ i ∈ C, rd_entry0_sat_l(i,s,h)) ∧
    mh_branch_sat_l(w,Q,T,x,b)⟫

/-- Interpret the fixed formula over the actual Jensen model on the
transitive closure of the pair of the ordinal code C and the input x. -/
def GhRelativeSuslinRead (w Q F h C x S : M.Domain) : Prop :=
  let L := relativeModel Z S
  ∃ v q f g c y : L.Domain,
    v.val = w ∧ q.val = Q ∧ f.val = F ∧ g.val = h ∧ c.val = C ∧ y.val = x ∧
    GhSuslinCodeHit (M:=L) v q f g c y

set_option maxHeartbeats 900000 in
/-- In every model of ZF, a *single* ordinal tree for B supplies a single
ordinal-subset code working at all reals; every bit of the payoff is read
inside L(C,x). We do not require a co-tree, DC, well-foundedness of the
ambient structure, or a choice of representatives depending on x. -/
theorem gh_suslin_code_reads_in_relative {w α Q F T : M.Domain}
    (hw : M.IsOmega w) (oa : M.IsOrdinal α)
    (prod : M.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F)
    (tree : Tree_d (M:=M) F T) :
    ∃ τ h C, M.IsOrdinal τ ∧ L_d Q ∧ L_d F ∧ L_d h ∧ M.MemberSubset C τ ∧
      ∀ x S, Seed (M:=M) C x S →
        (Tp_projection_d I w w Q F T x ↔ GhRelativeSuslinRead Z w Q F h C x S) := by
  obtain ⟨lq,lf,τ,h,ot,lh,bij⟩ := gh_constructible_word_dictionary Z hw oa prod fs
  obtain ⟨C,cs,nodes,recover⟩ := gh_tree_index_set Z lf lh bij tree.1
  refine ⟨τ,h,C,ot,lq,lf,lh,cs,?_⟩
  intro x S seed
  let L := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,
    (la_inner_l Z seed.transitive).full⟩
  have trS := seed.transitive
  let v : L.Domain := ⟨w,la_ordinal_l S (ZF.models_kpi_l Z) trS (hw.isOrdinal K)⟩
  let a : L.Domain := ⟨α,la_ordinal_l S (ZF.models_kpi_l Z) trS oa⟩
  let q : L.Domain := ⟨Q,la_of_l_l Z trS lq⟩
  let f : L.Domain := ⟨F,la_of_l_l Z trS lf⟩
  let g : L.Domain := ⟨h,la_of_l_l Z trS lh⟩
  let c : L.Domain := ⟨C,seed.contains_left Z⟩
  let y : L.Domain := ⟨x,seed.contains_right Z⟩
  let u : L.Domain := ⟨T,recover S trS c.property⟩
  have ov : L.IsOmega v := by
    obtain ⟨w',hw'⟩ := ZF.exists_omega W
    have eq := hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hw')
    exact (show v = w' from Subtype.ext eq) ▸ hw'
  have ao : L.IsOrdinal a := (KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa
  have pq : L.IsCartesianProduct J q v a := by
    obtain ⟨q',hp⟩ := ZF.exists_cartesianProduct W J v a
    have p' : M.IsCartesianProduct I (e.map q') w α := image_product_l e.map e.inj e.full hp
    have eq : q=q' := Subtype.ext (Z.1.eq_of_same_members _ _ fun i => (prod i).trans (p' i).symm)
    exact eq ▸ hp
  have ff : Fseq_space_d J v q f := by
    obtain ⟨f',hf⟩ := ZF.fseq_space_exists_l J W ov q
    have sf := image_fseq_l W Z e.map e.inj e.full ov hw hf
    have eq : f=f' := Subtype.ext (Z.1.eq_of_same_members _ _ fun i => (fs i).trans (sf i).symm)
    exact eq ▸ hf
  have tr : Tree_d (M:=L) f u := by
    refine ⟨fun s hs => e.mem.mp (tree.1 s.val hs),?_⟩
    intro s su b bf bs
    exact e.mem.mp (tree.2 s.val su b.val bf ((image_subset_iff_l e.map e.inj e.full).mpr bs))
  have rd (s : L.Domain) : L.mem s u ↔ L.mem s f ∧ ∃ i, L.mem i c ∧ Rd_entry_d i s g := by
    constructor
    · intro su
      obtain ⟨sf,i,ic,is'⟩ := (nodes s.val).mp su
      obtain ⟨j,jc,rfl⟩ := (e.full c i).mp ic
      exact ⟨sf,j,jc,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 j s g).mpr is'⟩
    · rintro ⟨sf,i,ic,is'⟩
      exact (nodes s.val).mpr ⟨sf,i.val,ic,
        (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 i s g).mp is'⟩
  have hit : Tp_projection_d J v v q f u y ↔ GhSuslinCodeHit (M:=L) v q f g c y := by
    constructor
    · rintro ⟨b,branch⟩
      exact ⟨u,b,rd,(mh_branch_iff_l W ov ff).mpr branch⟩
    · rintro ⟨t,b,tn,branch⟩
      obtain rfl : t = u := W.1.eq_of_same_members _ _ fun s => (tn s).trans (rd s).symm
      exact ⟨b,(mh_branch_iff_l W ov ff).mp branch⟩
  have proj := gh_ordinal_tree_projection_absolute W Z e (x:=y) ov ao pq ff fs tr
  constructor
  · intro p
    exact ⟨v,q,f,g,c,y,rfl,rfl,rfl,rfl,rfl,rfl,hit.mp (proj.mpr p)⟩
  · rintro ⟨v',q',f',g',c',y',ev,eq,ef,eg,ec,ey,yes⟩
    obtain rfl : v'=v := Subtype.ext ev
    obtain rfl : q'=q := Subtype.ext eq
    obtain rfl : f'=f := Subtype.ext ef
    obtain rfl : g'=g := Subtype.ext eg
    obtain rfl : c'=c := Subtype.ext ec
    obtain rfl : y'=y := Subtype.ext ey
    exact proj.mp (hit.mpr yes)

#print axioms gh_suslin_code_reads_in_relative

/-- Apply the test to the *actual* topological UB generator, without
assuming an ordinal tree, a Woodin cardinal, or any external closure
principle. This code is constructed in the ambient ZFC model. We do
not assert that this particular code belongs to L(A,R). -/
theorem gh_ub_generator_ordinal_code (C : M.Models ZFC) {w R A : M.Domain}
    (real : Baire_d (pairs C) w R) (ub : UniversalBaire (M:=M) w R A) :
    ∃ τ h D Q F, M.IsOrdinal τ ∧ L_d Q ∧ L_d F ∧ L_d h ∧ M.MemberSubset D τ ∧
      ∀ x, M.mem x R → ∀ S, Seed (M:=M) D x S →
        (M.mem x A ↔ GhRelativeSuslinRead (ZFC.models_zf_l C) w Q F h D x S) := by
  let W := ZFC.models_zf_l C
  obtainₛ p,emp := ⟪∅[M]⟫
  have ord : Cond_order_d M p p p := ⟨fun _ hx => (emp _ hx).elim,
    fun _ _ _ hx => (emp _ hx).elim,fun _ hx => (emp _ hx).elim⟩
  obtain ⟨α,Q,F,T,_,oa,pq,fs,tr,_,law,_⟩ := FMW.top_tree W C real ub p p ord
  obtain ⟨τ,h,D,ot,lq,lf,lh,bound,read⟩ := gh_suslin_code_reads_in_relative W real.1 oa pq fs tr
  exact ⟨τ,h,D,Q,F,ot,lq,lf,lh,bound,fun x xr S seed =>
    (law x (fn0_of_function_l (ZF.modelsKP W) ((real.2 x).mp xr))).1.symm.trans (read x S seed)⟩

#print axioms gh_ub_generator_ordinal_code

end UltimateL.Intro.RankMarker
