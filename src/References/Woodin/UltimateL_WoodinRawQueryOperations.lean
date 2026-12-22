import UltimateL_WoodinDerivedHCAbsoluteness
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSlot
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateBoundedTree
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection

/-! # Actual slot, common-row, and fixed-parameter query trees
The same checked tree reads the selected coordinate for new real tuples.
For one existence test, emptiness of the synchronized tree can be
certified by a lower rank, instead of an elementarity assumption. -/
namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Pull a given signed predicate tree back through a selected coordinate of
a finite real row. The very same tree computes that coordinate in every
full image for arbitrary *new* rows, not just images of old parameters.
Thus this part needs no L(ℝ) or external well-foundedness hypothesis. -/
theorem hc_actual_predicate_slot {w N H Q F T : M.Domain} (hw : M.IsOmega w)
    (digits : Npair_d I w N) (pair : M.IsCartesianProduct I Q w H)
    (words : Fseq_space_d I w Q F) (tree : Tree_d F T) {n : Nat} (slot : Fin n) :
    ∃ Tslot : M.Domain, Tree_d F Tslot ∧
      ∀ (E : Structure.{u}) (ZE : E.Models ZF) (e : FullMap M E) (v : Fin n → E.Domain) r,
        Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map N) v r →
        (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w)
          (e.map Q) (e.map F) (e.map Tslot) r ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w)
            (e.map Q) (e.map F) (e.map T) (v slot)) := by
  obtain ⟨Fω,realWords⟩ := ZF.fseq_space_exists_l I Z hw w
  obtain ⟨f,ff,select⟩ := kq_slot_l Z digits slot
  obtain ⟨g,map,eval⟩ := kq_letter_prefix_l Z realWords ff
  obtain ⟨U,ut,pull⟩ := tp_prefix_pull_l Z (P := H) map realWords words tree
  refine ⟨U,ut,?_⟩
  intro E ZE e v r raw
  have he := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have read := eval E ZE e.map e.inj e.full r (v slot) (select E ZE e.map e.inj e.full v r raw)
  exact (pull.image_l Z ZE e.map e.inj e.full hw he map words).projection_l ZE
    (pf_map_image_l Z ZE e.map e.inj e.full map) he
    (image_fseq_l Z ZE e.map e.inj e.full hw he realWords)
    (image_fseq_l Z ZE e.map e.inj e.full hw he words)
    (image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full pair)
    raw.real_l.1 (raw.real_l.2 slot) read

/-- Quantify an actual finite real row against a predicate slot and a
second lower query tree on the *same* pack. A new satisfying row upstairs
gives some satisfying row downstairs (not necessarily its preimage).
Both signs of a Wilson predicate can be supplied separately as T.
No complement catalog, large cardinals or accessibility are assumed. -/
theorem hc_shared_exists_slot_filtered {w N H Q F T H' Q' F' V : M.Domain}
    (hw : M.IsOmega w) (digits : Npair_d I w N)
    (p : M.IsCartesianProduct I Q w H) (f : Fseq_space_d I w Q F) (t : Tree_d F T)
    (q : M.IsCartesianProduct I Q' w H') (f' : Fseq_space_d I w Q' F') (hV : Tree_d F' V)
    (E : Structure.{u}) (ZE : E.Models ZF) (e : FullMap M E) {n : Nat} (slot : Fin n) :
    let J := kp_pair_l (ZF.modelsKP ZE)
    (∃ (v : Fin n → M.Domain) (r : M.Domain), Kq_raw_d I w N v r ∧
      Tp_projection_d I w w Q F T (v slot) ∧ Tp_projection_d I w w Q' F' V r) ↔
    ∃ (v : Fin n → E.Domain) (r : E.Domain), Kq_raw_d J (e.map w) (e.map N) v r ∧
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) (v slot) ∧
      Tp_projection_d J (e.map w) (e.map w) (e.map Q') (e.map F') (e.map V) r := by
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨S,st,read⟩ := hc_actual_predicate_slot C hw digits p f t slot
  let idM := FullMap.identity M
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have dg := kq_digits_image_l Z ZE e.map e.inj e.full digits
  constructor
  · rintro ⟨v,r,raw,yes,filter⟩
    have src := (read M Z idM v r raw).mpr yes
    have up := Tp_projection_d.image_l Z ZE e.map e.inj e.full p src
    have fr := (rq_fn_image_l Z ZE e.map e.inj e.full w w r).mp raw.real_l.1
    obtain ⟨v',raw'⟩ := kq_raw_decode_l ZE dg fr n
    exact ⟨v',e.map r,raw',(read E ZE e v' (e.map r) raw').mp up,
      Tp_projection_d.image_l Z ZE e.map e.inj e.full q filter⟩
  · rintro ⟨v,r,raw,yes,filter⟩
    apply Classical.byContradiction
    intro no
    have dis x (xs : Tp_projection_d I w w Q F S x) (xv : Tp_projection_d I w w Q' F' V x) : False := by
      have fr := fn0_of_function_l (ZF.modelsKP Z) (xs.elim fun _ h => h.2.2.1)
      obtain ⟨v₀,raw₀⟩ := kq_raw_decode_l Z digits fr n
      exact no ⟨v₀,x,raw₀,(read M Z idM v₀ x raw₀).mp xs,xv⟩
    exact tp_disjoint_image_l Z ZE e.map e.inj e.full hw hw' (ZFC.dc_l I C hw) p q f f' st hV dis
      r ((read E ZE e v r raw).mpr yes) filter

/-- A checked pin on one row coordinate. Its upper projection contains
precisely the codes with that coordinate equal to the checked real; a new
real cannot pass by using an extra branch. -/
theorem hc_pin_query_slot {w N a : M.Domain} (hw : M.IsOmega w)
    (digits : Npair_d I w N) (real : Fn0_d w w a) {n : Nat} (i : Fin n) :
    ∃ Q F T, M.IsCartesianProduct I Q w w ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
      ∀ (E : Structure.{u}) (ZE : E.Models ZF) (e : FullMap M E) (v : Fin n → E.Domain) r,
        Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map N) v r →
        (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w)
          (e.map Q) (e.map F) (e.map T) r ↔ v i = e.map a) := by
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I w w
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain ⟨u,fu,zip⟩ := td_zip_exists_l Z prod real real
  obtain ⟨S,cut⟩ := hg_section_exists_l Z F u
  have wf := fn0_function_l (ZF.modelsKP Z) fu
  have selfBranch := (hg_section_branch_l Z hw words cut wf wf).mpr rfl
  have pos : Tp_projection_d I w w Q F S a :=
    (tp_zip_branch_l Z prod real).mpr ⟨a,u,real,fu,zip,selfBranch⟩
  obtain ⟨T,ht,slot⟩ := hc_actual_predicate_slot C hw digits prod words (hg_section_tree_l cut) i
  refine ⟨Q,F,T,prod,words,ht,?_⟩
  intro E ZE e v r raw
  let J := kp_pair_l (ZF.modelsKP ZE)
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have words' := image_fseq_l Z ZE e.map e.inj e.full hw hw' words
  have cut' := image_hg_section_l e.map e.inj e.full cut
  have fu' := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    e.map e.inj e.full wf
  have ground := Tp_projection_d.image_l Z ZE e.map e.inj e.full prod pos
  refine (slot E ZE e v r raw).trans ⟨?_,fun eq => eq.symm ▸ ground⟩
  intro test
  obtain ⟨x,xf,xb,xp⟩ := test
  obtain ⟨y,yf,yb,yp⟩ := ground
  obtain rfl : x = e.map u := (hg_section_branch_l ZE hw' words' cut' fu' xf).mp xb
  obtain rfl : y = e.map u := (hg_section_branch_l ZE hw' words' cut' fu' yf).mp yb
  obtain ⟨d,left⟩ := tp_left_l J ZE
    (image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full prod)
  exact ((left.projection_l J ZE xf).mpr xp).unique_l J ZE.1 ((left.projection_l J ZE yf).mpr yp)

/-- Construct the common tree, from a bounded matrix and any finite tuple
of fixed parameters, on one shared real row. The parameters may repeat and
the slots need not be distinct. Every upper checked image reads all new
rows and the actual fixed parameters, not just checked codes. -/
theorem hc_bounded_query_with_pins {w N : M.Domain} (hw : M.IsOmega w)
    (digits : Npair_d I w N) {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed) (bounded : φ.IsDelta0)
    {m : Nat} (pin : Fin m → Fin n) (a : Fin m → M.Domain) (af : ∀ i, Fn0_d w w (a i)) :
    ∃ H Q F T, M.IsCartesianProduct I Q w H ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
      ∀ (E : Structure.{u}) (ZE : E.Models ZF) (e : FullMap M E) (v : Fin n → E.Domain) r,
        Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map N) v r →
        ∀ free, (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w)
          (e.map Q) (e.map F) (e.map T) r ↔
          Formula.satisfies ⟨v,fun _ => free⟩ φ ∧ ∀ l, v (pin l) = e.map (a l)) := by
  induction m with
  | zero =>
    obtain ⟨F₀,fs⟩ := ZF.fseq_space_exists_l I Z hw w
    obtain ⟨Q,F,T,prod,words,tree,read⟩ := kq_bounded_tree_l C hw digits fs φ closed bounded
    refine ⟨w,Q,F,T,prod,words,tree,?_⟩
    intro E ZE e v r raw free
    have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
    exact (read E ZE e.map e.inj e.full hw' v r raw free).trans
      ⟨fun h => ⟨h,fun l => Fin.elim0 l⟩,And.left⟩
  | succ m ih =>
    obtain ⟨H,Q,F,T,p,fs,ht,test⟩ :=
      ih (fun j => pin j.succ) (fun j => a j.succ) (fun j => af j.succ)
    obtain ⟨Q',F',T',p',fs',ht',test'⟩ := hc_pin_query_slot C hw digits (af 0) (pin 0)
    obtain ⟨D,L,G,V,pV,fV,tV,_,both⟩ := tp_projection_inter_l Z hw p p' fs fs' ht ht'
    refine ⟨D,L,G,V,pV,fV,tV,?_⟩
    intro E ZE e v r raw free
    have he := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
    refine (both E ZE e.map e.inj e.full he r).trans
      ((and_congr (test E ZE e v r raw free) (test' E ZE e v r raw)).trans ?_)
    exact ⟨fun ⟨⟨h,tail⟩,head⟩ => ⟨h,Fin.cases head tail⟩,
      fun ⟨h,all⟩ => ⟨⟨h,fun j => all j.succ⟩,all 0⟩⟩

#print axioms hc_actual_predicate_slot
#print axioms hc_shared_exists_slot_filtered
#print axioms hc_pin_query_slot
#print axioms hc_bounded_query_with_pins
end UltimateL.Intro.WeakCollapse
