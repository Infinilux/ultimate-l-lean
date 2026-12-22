import UltimateL_CaptureHull
import UltimateL_PrelimSyntax

/-!
# From native choice graphs to the two-relation Skolem operations

For every nonempty transitive carrier and every coded predicate,
we construct the actual graph required by the capture and projection
arguments. The choice is uniform in the small model H, including the
zero-parameter case. This does not say the chosen graph is definable
over its carrier, which is the separate restricted-graph issue.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω A W c R u₀ U S T D G : M.Domain}

/-- A finite input containing only the actual parameters. When there
are no parameters, it is empty; otherwise its zeroth coordinate repeats
the first parameter. Thus no base point is required to belong to H. -/
private theorem input (Z : M.Models ZF) (hw : M.IsOmega ω)
    {n : Nat} {v : Fin (n+1) → M.Domain} (hv : ∀ i, Num_d i.val (v i))
    (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) A) :
    ∃ d s, M.mem d ω ∧ M.IsSetFunctionFromTo I s d A ∧
      (∀ H, (∀ i, M.mem (a i) H) → M.IsSetFunctionFromTo I s d H) ∧
      (∀ i : Fin n, M.mem (v i.succ) d ∧ M.PairMember I (v i.succ) (a i) s) := by
  cases n with
  | zero =>
    obtain ⟨e, he, heω⟩ := hw.1.1
    have empty (B : M.Domain) : M.IsSetFunctionFromTo I e e B :=
      ⟨(Structure.IsSequenceOfLength.empty I he).2.1,
        (Structure.IsSequenceOfLength.empty I he).2.2, fun x hx => (he x hx).elim⟩
    exact ⟨e, e, heω, empty A, fun H _ => empty H, fun i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨d, hd⟩ := num_exists_l (ZF.modelsKP Z) (m+2)
    obtain ⟨E, de⟩ := ZF.exists_functionSpace Z I d A
    have inj : Function.Injective v := by
      intro i j h
      exact Fin.ext (num_injective_l (ZF.modelsKP Z) (hv i) (h.symm ▸ hv j))
    let b := push (a 0) a
    have hb : ∀ i, M.mem (b i) A := push_mem (ha 0) ha
    obtain ⟨s, hs, val⟩ := senv_params_l I Z de ⟨a 0, ha 0⟩ v b inj
      (fun i => num_lt_l Z.1 (hv i) hd i.isLt) hb
    have fn := (de s).mp hs
    refine ⟨d,s,num_mem_l Z.1 hw hd,fn,?_,?_⟩
    · intro H hh
      refine ⟨fn.1, fn.2.1, ?_⟩
      intro x hx
      obtain ⟨i, hi⟩ := (num_members_l Z.1 hd).mp hx
      obtain rfl := num_unique_l Z.1 hi (hv i)
      exact ⟨b i,push_mem (hh 0) hh i,val i⟩
    · intro i
      have hi := val i.succ
      simp only [b, push_succ] at hi
      exact ⟨num_lt_l Z.1 (hv i.succ) hd i.succ.isLt,hi⟩

/-- Realize every external first-order formula by one native operation.
The formula is compiled once. Its argument tuple and label are independent
of the candidate substructure H. -/
theorem skolem_of_internal (Z : M.Models ZF) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet A) (pred : Spred_d I c A W R)
    (op : Ssk_d I ω c A u₀ U S T D G) :
    SkolemGraph I ω A D T G (fun x y => Rd_entry_d x y W) := by
  have count := ZF.countable_product_l I Z hw (scode_countable_l I Z hw op.codes)
    (ZF.exists_inclusionInjection Z I (source := ω) (fun _ h => h)) op.labels
  refine ⟨op.graph, count, ?_⟩
  intro n φ a ha existsWitness
  obtain ⟨l,m,F,k,v,fm,hv,compile⟩ := source_compile_l I Z hw φ.compile φ.compile_closed
  obtain ⟨d,s,dω,fs,small,args⟩ := input I Z hw hv a ha
  have iω := num_mem_l Z.1 hw (hv 0)
  obtain ⟨t,ht⟩ := I.total l (v 0)
  obtain ⟨p,hp⟩ := I.total t s
  have tT := (op.labels t).mpr ⟨l,(op.codes l).mpr ⟨m,F,k,fm⟩, v 0,iω,ht⟩
  have pD := (op.domain p).mpr ⟨t,tT,s,(op.params s).mpr ⟨d,dω,fs⟩,hp⟩
  obtain ⟨x,xa,edge⟩ := op.graph.2.2 p pD
  obtain ⟨f,fill,ff⟩ := senv_fill_exists_l I Z (ω := ω) fs op.point
  obtain ⟨E,he⟩ := ZF.exists_functionSpace Z I ω A
  let L := smdl_structure_l I (R := R) pred.1.2.1
  let ρ : Env L n := ⟨fun i => ⟨a i,ha i⟩,fun _ => ⟨u₀,op.point⟩⟩
  have read (y : M.Domain) (ya : M.mem y A) :
      Ssk_wit_d I ω c A u₀ l (v 0) s y ↔
      Sat M (fun a b => Rd_entry_d a b W) A φ (push y a) := by
    obtain ⟨g,update,gf⟩ := senv_update_exists_l I Z ff iω ya
    let y' : L.Domain := ⟨y,ya⟩
    have map : ∀ i, M.PairMember I (v i) ((ρ.push y').bound i).val g := by
      intro i
      refine Fin.cases ((update.2 _ _).mpr (Or.inl ⟨rfl,rfl⟩)) (fun j => ?_) i
      have ne : v j.succ ≠ v 0 := by
        intro eq
        have h := num_injective_l (ZF.modelsKP Z) (hv j.succ) (eq.symm ▸ (hv 0))
        simp only [Fin.val_succ, Fin.val_zero] at h
        omega
      rw [show ((ρ.push y').bound j.succ).val = a j by
        simp only [Env.push, fin_cases_succ]; rfl]
      exact (update.2 _ _).mpr (Or.inr ⟨ne,(fill.2 _ _).mpr
        ⟨num_mem_l Z.1 hw (hv j.succ),Or.inl (args j)⟩⟩)
    refine (ssk_wit_decode_l I Z.1 dω fs fill update).trans
      ((satisfies_decode_l I Z.1 pred.1 fm he).trans
        ((compile A R pred.1.2.1 E he g ((he g).mpr gf) (ρ.push y') map).trans ?_))
    have hs := Form.compile_sat I pred (ZF.modelsKP Z) tr φ (ρ.push y')
    rw [push_values I pred ρ y'] at hs
    exact hs
  refine ⟨x,(read x xa).mp ?_,fun H h => ⟨d,s,t,p,dω,small H h,tT,hp,edge⟩⟩
  rcases op.value_l I ht hp edge with h|no
  · exact h
  · obtain ⟨y,ya,sat⟩ := existsWitness
    exact (no.1 ⟨y,ya,(read y ya).mpr sat⟩).elim

theorem skolem_exists (C : M.Models ZFC) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet A) (ne : ∃ x, M.mem x A) (wa : Sub M W A) :
    ∃ D T G S, SkolemGraph I ω A D T G (fun x y => Rd_entry_d x y W) ∧
      Fseq_space_d I ω A S ∧ M.IsCartesianProduct I D T S ∧
      ∀ H, Sub M H A → Fc_closed_d I ω T G H → InternalElem I ω A W H := by
  let Z := ZFC.models_zf_l C
  obtain ⟨c,R,pred⟩ := spred_exists_l I Z ne wa
  obtain ⟨u₀,U,S,T,D,G,op⟩ := ssk_exists_l I C hw c ne
  refine ⟨D,T,G,S,skolem_of_internal I Z hw tr pred op,op.params,op.domain,?_⟩
  intro H ha closed
  obtain ⟨a,b,sub,el⟩ := selem_of_skolem_l I Z hw pred.1 op.codes ha
    (op.point_mem_l I Z hw pred.1 closed) (op.closed_l I ha closed)
  exact ⟨c,R,a,b,pred,sub,el⟩


/-- Produce an elementary witness algebra containing the two target
parameters. We do not require the graph W to have low rank: the new
rank level is chosen *after* W. -/
theorem large_skolem (C : M.Models ZFC) (hw : M.IsOmega ω) (W f B : M.Domain) :
    ∃ A D T G S, M.TransitiveSet A ∧ M.mem f A ∧ M.mem B A ∧
      SkolemGraph I ω A D T G (fun x y => Rd_entry_d x y W) ∧
      Fseq_space_d I ω A S ∧ M.IsCartesianProduct I D T S ∧
      ∀ H, Sub M H A → Fc_closed_d I ω T G H → InternalElem I ω A W H := by
  let Z := ZFC.models_zf_l C
  obtain ⟨p,hp⟩ := KP.exists_pair (ZF.modelsKP Z) f B
  obtain ⟨q,hq⟩ := KP.exists_pair (ZF.modelsKP Z) W p
  obtain ⟨_,A,rank,qa⟩ := ZF.v_cover_l I Z q
  have tr := v_transitive_l I rank
  have pa := tr q qa p ((hq _).mpr (Or.inr rfl))
  have wa := tr q qa W ((hq _).mpr (Or.inl rfl))
  obtain ⟨D,T,G,S,op,seq,prod,int⟩ := skolem_exists I C hw tr ⟨q,qa⟩ (tr W wa)
  exact ⟨A,D,T,G,S,tr,tr p pa f ((hp _).mpr (Or.inl rfl)),
    tr p pa B ((hp _).mpr (Or.inr rfl)),op,seq,prod,int⟩

end UltimateL.CaptureModel
