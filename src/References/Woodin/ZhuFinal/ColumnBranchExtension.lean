import ColumnTreeTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W M : Structure.{0}} (AC : W.Models ZFC) (Z : M.Models ZF)
local_alias "T" => ZFC.models_zf_l AC
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z AC in
theorem mathias_branch_in_extension (e : FullMap W M)
    {P L F X U w : W.Domain} {H h : M.Domain}
    (hw : W.IsOmega w) (space : Fseq_space_d I w X F) (ult : Maximal_d (ℳ:=W) X U)
    (pc : ∀ p,W.mem p P ↔ MathiasCondition T w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ W.mem p P ∧ W.mem q P ∧ MathiasOrder p q)
    (O : Cond_order_d W P L P) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d W P L P (fun p=>M.mem (e.map p) H))
    (hf : M.IsSetFunctionFromTo J h (e.map w) (e.map X))
    (fit : ∀ p t C,KPair_d W p t C → MathiasTree T w F X U t C →
      (M.mem (e.map p) H ↔ TreeFits (M:=M) (e.map F) h (e.map t) (e.map C))) :
    let E := extension_l W T P L P (fun p=>M.mem (e.map p) H)
    ∃ (CE : E.Models ZFC) (b : W.Domain) (k : FullMap W E) (j : FullMap E M) (v : E.Domain),
      M.mem (e.map b) H ∧ (∀ a,j.map (k.map a)=e.map a) ∧
      (∀ x,ActualQValue T e P L P H x (j.map x)) ∧
      (∀ a,E.IsOrdinal a → ∃ i,W.IsOrdinal i ∧ k.map i=a) ∧
      E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) v (k.map w) (k.map X) ∧ j.map v=h := by
  let E := extension_l W T P L P (fun p=>M.mem (e.map p) H)
  obtain ⟨CE,b,k,j,H',bg,law,align,he,ord,ords,gr⟩ := actual_generic_envelope AC Z e O hH gen
  let ZE := ZFC.models_zf_l CE
  let K := ZF.modelsKP ZE
  let J' := kp_pair_l K
  have hh' : E.MemberSubset H' (k.map P) := by
    intro p ph
    have jh : M.mem (j.map p) H := by
      have h' : M.mem (j.map p) (j.map H') := j.mem.mpr ph
      rw [he] at h'
      exact h'
    have jp := hH _ jh
    have jp' : M.mem (j.map p) (j.map (k.map P)) := (align P).symm ▸ jp
    exact j.mem.mp jp'
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have empty : ∀ a,¬ E.mem a (k.map o) := by
    intro a ha
    obtain ⟨z,zo,_⟩ := (k.full o a).mp ha
    exact oe z zo
  let o' := k.map o
  have trivial p t C (ph : E.mem (k.map p) H') (pair : KPair_d W p t C) :
      BitFit (M:=E) o' o' o' (k.map t) := by
    rintro i x ix
    exact iff_of_false (empty x) (fun ⟨q,_,qo⟩=>empty q qo)
  have ge : Generic_d W P L P (fun p=>E.mem (k.map p) H') := by
    have eq : (fun p=>E.mem (k.map p) H')=(fun p=>M.mem (e.map p) H) :=
      funext fun p=>propext (gr p).symm
    rw [eq]; exact gen
  obtain ⟨v,vf,_,read⟩ := mathias_generic_branch ZE T k hw space ult pc order O hh' ge trivial
  have jf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) j.map j.inj j.full vf
  have jf' : M.IsSetFunctionFromTo J (j.map v) (e.map w) (e.map X) := by
    rw [←align w,←align X]; exact jf
  have eq : j.map v=h := by
    apply jf'.1.1.eq_of_pairMember_iff Z.1 hf.1.1
    intro i x
    by_cases iw : M.mem i (e.map w)
    · obtain ⟨n,nw,rfl⟩ := (e.full w i).mp iw
      obtain ⟨D,dense,dr⟩ := mathias_digit_dense T hw space ult pc order O nw
      obtain ⟨p,pg,pd⟩ := gen.meets b bg D (fun q qq=>dense.2 q qq.1 qq.2.1)
      obtain ⟨pp,t,C,pair,a,na⟩ := (dr p).mp pd
      obtain ⟨s,V,ps,tree⟩ := (pc p).mp pp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pair ps
      have tf := ((fit p t C pair tree).mp pg).1
      have tv := ((read p t C pair tree).mp ((gr p).mp pg)).1
      have tv' : M.MemberSubset (e.map t) (j.map v) := by
        rw [←align t]
        exact (image_subset_iff_l j.map j.inj j.full).mpr tv
      have ent := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 ..).mp na
      obtain ⟨q,qa,qt⟩ := ent
      have one : Rd_entry_d (e.map n) (e.map a) (j.map v) := ⟨q,qa,tv' q qt⟩
      have two : Rd_entry_d (e.map n) (e.map a) h := ⟨q,qa,tf q qt⟩
      exact ⟨fun nx=>(jf'.1.2 _ _ _ nx one).symm ▸ two,fun nx=>(hf.1.2 _ _ _ nx two).symm ▸ one⟩
    · exact iff_of_false (fun h=>iw (jf'.input_mem_of_pairMember h)) (fun h=>iw (hf.input_mem_of_pairMember h))
  exact ⟨CE,b,k,j,v,bg,align,law,ords,vf,eq⟩

#print axioms mathias_branch_in_extension
end UltimateL.RouteCol
