import UltimateL_WoodinRemarkGame
import YesMetaZFC.SetTheory.Card.FiniteSequenceLift
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffModelMinimum
import YesMetaZFC.SetTheory.Ord.DefinableMinimum
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax

/-! Internal real-parameter decoding for relative Jensen classes.
The ordinal candidate is minimized; no choice of a real witness is made. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

variable (J : kpair_convention_l.Interpretation M) in
set_predicate RealOrdinalDecoder_d / realOrdinalDecoder_m (ω R S F q n r x) in M using J :=
  ⟪∃ t s p, Fr_read_d(ω,R,n,r,t) ∧ Fn0_d(n,S,s) ∧
    (∀ i a, rd_entry0_sat_l(i,a,s) ↔ (∃ b, rd_entry0_sat_l(i,b,t) ∧ rd_entry0_sat_l(b,a,F))) ∧
    kpair0_sat_l(p,S,s) ∧ ob_eval_sat_l(q,p,x)⟫

/-- The exact decoder is a partial function in its ordinal, length, and real arguments. -/
theorem real_ordinal_decoder_unique {ω R S F q n r x y : M.Domain}
    (real : Baire_d I ω R)
    (hx : RealOrdinalDecoder_d I ω R S F q n r x)
    (hy : RealOrdinalDecoder_d I ω R S F q n r y) : x = y := by
  obtain ⟨t,s,p,rt,ns,ts,ps,px⟩ := hx
  obtain ⟨u,v,o,ru,nv,uv,ov,oy⟩ := hy
  have ff a (h : M.mem a R) := fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp h)
  have tu := fr_read_unique_l (ZF.modelsKP Z) ff rt ru
  subst u
  have eq := (fn0_function_l (ZF.modelsKP Z) ns).1.1.eq_of_pairMember_iff Z.1
    (fn0_function_l (ZF.modelsKP Z) nv).1.1 (fun i a => (ts i a).trans (uv i a).symm)
  subst v
  have eq := I.unique ps ov
  subst o
  exact ob_eval_unique_l I Z px oy

/-- Every actual relative class element has a single-real decoder, using a
fixed internal chart on its transitive seed. Its hidden finite sequence
is finite in the model, without an assumption of standard ω. -/
theorem real_ordinal_decoder_exists {ω R S F x : M.Domain}
    (real : Baire_d I ω R) (tr : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo I F R S) (fO : M.IsSetSurjectiveOnto I F R S)
    (xL : La_d S x) :
    ∃ q n r, M.IsOrdinal q ∧ M.mem n ω ∧ M.mem r R ∧
      RealOrdinalDecoder_d I ω R S F q n r x := by
  have hx : Op_d S x := ha_oa_l (la_hereditary_l Z (hp_transitive_parameter_l Z tr) xL)
  obtain ⟨n,s,p,hn,sF,ps,sx⟩ := (op_statement_l Z real.1).mp hx
  obtain ⟨q,qx⟩ := (ob_code_l I Z).mp sx
  obtain ⟨t,tF,rel⟩ := ZF.fseq_lift_l I Z real.1 fO hn sF
  have ff a (h : M.mem a R) := fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp h)
  obtain ⟨r,rfn,rt⟩ := fr_encode_l Z real.1 hn ff (fn0_of_function_l (ZF.modelsKP Z) tF)
  refine ⟨q,n,r,qx.elim (fun _ h => od_eval_ordinal_l I Z h.1),hn,
    (real.2 r).mpr (fn0_function_l (ZF.modelsKP Z) rfn),
    t,s,p,rt,fn0_of_function_l (ZF.modelsKP Z) sF,?_,ps,qx⟩
  intro i a
  constructor
  · intro ia
    obtain ⟨b,_,ib⟩ := tF.2.2 i (sF.input_mem_of_pairMember ia)
    exact ⟨b,ib,rel i b a ib ia⟩
  · rintro ⟨b,ib,ba⟩
    obtain ⟨a',_,ia'⟩ := sF.2.2 i (tF.input_mem_of_pairMember ib)
    have eq := fF.1.2 b a a' ba (rel i b a' ib ia')
    exact eq ▸ ia'

variable (J : kpair_convention_l.Interpretation M) in
set_predicate RealOrdinalAvailable_d / realOrdinalAvailable_m (ω R S F B q) in M using J :=
  ⟪∃ n ∈ ω, ∃ r ∈ R, ∃ x ∈ B, RealOrdinalDecoder_d(ω,R,S,F,q,n,r,x)⟫

/-- A nonempty internal subset of the actual relative Jensen class has a
least ordinal decoder. No real witness is selected as part of its value. -/
theorem real_ordinal_least {ω R S F B : M.Domain}
    (real : Baire_d I ω R) (tr : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo I F R S) (fO : M.IsSetSurjectiveOnto I F R S)
    (bL : ∀ x, M.mem x B → La_d S x) (nonempty : ∃ x, M.mem x B) :
    ∃ q, M.IsOrdinal q ∧ RealOrdinalAvailable_d I ω R S F B q ∧
      ∀ p, M.mem p q → ¬ RealOrdinalAvailable_d I ω R S F B p := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨q,n,r,oq,nω,rR,dec⟩ := real_ordinal_decoder_exists Z real tr fF fO (bL x hx)
  let φ : UnarySchema 5 := { code := closedₛ
    (realOrdinalAvailable_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest) }
  let ρ : Env M 5 := ⟨fun i => [ω,R,S,F,B].get i,fun _ => S⟩
  have read p : φ.denote ρ p ↔ RealOrdinalAvailable_d I ω R S F B p := by
    simp only [schema_eval, φ, realOrdinalAvailable_sat_l I Z.1]
    rfl
  obtain ⟨p,op,hp,min⟩ := ZF.ordinal_min_l Z φ ρ oq ((read q).mpr ⟨n,nω,r,rR,x,hx,dec⟩)
  exact ⟨p,op,(read p).mp hp,fun q hq h => min q hq ((read q).mpr h)⟩

open YesMetaZFC.SetTheory.Internal

variable (J : kpair_convention_l.Interpretation M) in
set_predicate RealOrdinalSkolemMin_d / realOrdinalSkolemMin_m (ω R S F B q) in M using J :=
  ⟪Formula.satisfies_isOrdinal_iff(q) ∧ RealOrdinalAvailable_d(ω,R,S,F,B,q) ∧
    (∀ p ∈ q, ¬ RealOrdinalAvailable_d(ω,R,S,F,B,p))⟫

theorem real_ordinal_skolem_min_unique {ω R S F B q p : M.Domain}
    (h : RealOrdinalSkolemMin_d I ω R S F B q)
    (g : RealOrdinalSkolemMin_d I ω R S F B p) : q = p := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) h.1 g.1 with e | lt | gt
  · exact e
  · exact False.elim (g.2.2 q lt h.2.1)
  · exact False.elim (h.2.2 p gt g.2.1)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate RealSkolemHit_d / realSkolemHit_m (ω R S F c X u a i s n r x) in M using J :=
  ⟪∃ B q, (∀ y, y ∈ B ↔ y ∈ X ∧ ssk_wit_sat_l(ω,c,X,u,a,i,s,y)) ∧
    RealOrdinalSkolemMin_d(ω,R,S,F,B,q) ∧ x ∈ B ∧
    RealOrdinalDecoder_d(ω,R,S,F,q,n,r,x)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate RealSkolemValue_d / realSkolemValue_m (ω R S F c X u a i s n r x) in M using J :=
  ⟪RealSkolemHit_d(ω,R,S,F,c,X,u,a,i,s,n,r,x) ∨
    ((¬ ∃ y, RealSkolemHit_d(ω,R,S,F,c,X,u,a,i,s,n,r,y)) ∧
      Formula.satisfies_extensionalEq_iff_eq(x,u))⟫

/-- A real at the minimum rank determines at most one witness. -/
theorem real_skolem_hit_unique {ω R S F c X u a i s n r x y : M.Domain}
    (real : Baire_d I ω R)
    (h : RealSkolemHit_d I ω R S F c X u a i s n r x)
    (g : RealSkolemHit_d I ω R S F c X u a i s n r y) : x = y := by
  obtain ⟨B,q,Bw,qmin,_,hx⟩ := h
  obtain ⟨D,p,Dw,pmin,_,hy⟩ := g
  have eq := Z.1.eq_of_same_members B D fun w => (Bw w).trans (Dw w).symm
  subst D
  have eq := real_ordinal_skolem_min_unique Z qmin pmin
  subst p
  exact real_ordinal_decoder_unique Z real hx hy

/-- One deterministic actual Skolem output per attempted code. Failure
of a code gives the fixed global base point, not a choice from a witness set. -/
theorem real_skolem_value_total {ω R S F c X u a i s n r : M.Domain}
    (real : Baire_d I ω R) (uX : M.mem u X) :
    ∃ x, M.mem x X ∧ RealSkolemValue_d I ω R S F c X u a i s n r x ∧
      ∀ y, RealSkolemValue_d I ω R S F c X u a i s n r y → x = y := by
  classical
  by_cases has : ∃ x, RealSkolemHit_d I ω R S F c X u a i s n r x
  · obtain ⟨x,hx⟩ := has
    have xX : M.mem x X := by
      obtain ⟨B,q,hB,_,xB,_⟩ := hx
      exact ((hB x).mp xB).1
    exact ⟨x,xX,.inl hx,fun _ hy => hy.elim (real_skolem_hit_unique Z real hx)
      (fun no => (no.1 ⟨x,hx⟩).elim)⟩
  · exact ⟨u,uX,.inr ⟨has,rfl⟩,fun y hy => hy.elim (fun h => (has ⟨y,h⟩).elim)
      (fun h => h.2.symm)⟩

/-- For each satisfiable **internal** coded formula, one of the reals at
its *least ordinal* decodes a genuine witness. This does not select the
real simultaneously over formulas or parameter sequences. -/
theorem real_skolem_hit_exists {ω R S F c X u a i s : M.Domain}
    (real : Baire_d I ω R) (tr : M.TransitiveSet S)
    (fF : M.IsSetFunctionFromTo I F R S) (fO : M.IsSetSurjectiveOnto I F R S)
    (xL : ∀ x, M.mem x X → La_d S x)
    (has : ∃ x, M.mem x X ∧ Ssk_wit_d I ω c X u a i s x) :
    ∃ n r x, M.mem n ω ∧ M.mem r R ∧ M.mem x X ∧ Ssk_wit_d I ω c X u a i s x ∧
      RealSkolemHit_d I ω R S F c X u a i s n r x := by
  obtainₛ B, hB := ⟪x ∈ X | ssk_wit_sat_l(ω,c,X,u,a,i,s,x)⟫ using I
  obtain ⟨q,qo,qh,min⟩ := real_ordinal_least Z real tr fF fO
    (fun x hx => xL x ((hB x).mp hx).1) (has.imp fun x h => (hB x).mpr h)
  obtain ⟨n,nω,r,rR,x,xB,dec⟩ := qh
  have hB' x : M.mem x B ↔ M.mem x X ∧ Ssk_wit_d I ω c X u a i s x := hB x
  exact ⟨n,r,x,nω,rR,((hB x).mp xB).1,((hB x).mp xB).2,B,q,hB',⟨qo,⟨n,nω,r,rR,x,xB,dec⟩,min⟩,xB,dec⟩

end UltimateL.Intro.Remark44.Bounded

