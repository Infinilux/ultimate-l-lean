import UltimateL_WoodinOrdinaryCompatibility

/-! Every ordinary condition is refined by an image of the finite
support product. First locate each *cell*, then bound the internally
finite set of indices; finally make one simultaneous choice up to that
bound. No external finite enumeration enters the argument. -/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryTailProof
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A K P R Q S L F : M.Domain} {α : M.Domain → M.Domain}

set_predicate Hit / hit_m (L v i) in M :=
  ⟪∃ s t, Row(L,i,s,t) ∧ v ∈ t⟫

set_predicate MeetRow / meetRow_m (L q i s) in M :=
  ⟪∃ t, Row(L,i,s,t) ∧ ∀ v ∈ q, Hit(L,v,i) → v ∈ t⟫

private noncomputable def hitSchema : BinarySchema 1 :=
  ⟨closedₛ hit_m (.bound 2) (.bound 1) .newest⟩
private noncomputable def meetSchema : BinarySchema 2 :=
  ⟨closedₛ meetRow_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
private def hitEnv (L : M.Domain) : Env M 1 := ⟨fun _ => L,fun _ => L⟩
private def meetEnv (L q : M.Domain) : Env M 2 := ⟨fun i => [L,q].get i,fun _ => L⟩

include C in
private theorem readHit (L v i : M.Domain) :
    hitSchema.denote (hitEnv L) v i ↔ Hit (M:=M) L v i := by
  simp only [hitSchema,schema_eval,hit_sat_l Z.1]
  rfl

include C in
private theorem readMeet (L q i s : M.Domain) :
    meetSchema.denote (meetEnv L q) i s ↔ MeetRow (M:=M) L q i s := by
  simp only [meetSchema,schema_eval,meetRow_sat_l Z.1]
  rfl

variable (d : OrdinaryTable Z w δ A L α) (hi : Levy Z w δ K Q S)
    (graph : FoldGraph M P Q L F)

include d hi in
private theorem cell_hit {q v : M.Domain} (hq : M.mem q Q) (vq : M.mem v q) :
    ∃ i, M.mem i w ∧ Hit (M:=M) L v i := by
  obtain ⟨fq,val⟩ := (hi.conditions q).mp hq
  obtain ⟨x,a,c⟩ := fq.1.1.1 v vq
  have cv := (prep_kpair_iff_l Z.1 I _ _ _).mp c
  obtain ⟨γ,gd,k,kw,cx,ag⟩ := val x a ⟨v,cv,vq⟩
  obtain ⟨i,iw,gi,after⟩ := Ladder.locate C d.ladder (α:=α) (fun n nw => (d.cuts n nw).2) gd
  obtain ⟨j,_,_,_,_,_,_,_,D,_,_,_,_,jw,succ,_,lo,mid,tail,_,_,dense,rows⟩ := d.rows i iw
  have gj := after j succ jw
  have zf := Z
  obtainₛ t,sing := ⟪{v}⟫
  have sub : M.MemberSubset t q := fun b bt => ((sing b).mp bt).symm ▸ vq
  have fn := (pfn_subset_l I fq.1 sub).1
  have td := (tail.conditions t).mpr
  have inD : M.mem t D := by
    apply td
    refine ⟨(mid.conditions t).mpr ⟨⟨⟨fn,?_⟩,ZF.finite_subset_l I Z fq.2 sub⟩,?_⟩,?_⟩
    · rintro y b ⟨r,cr,rt⟩
      have er := (sing r).mp rt
      subst r
      obtain ⟨ey,eb⟩ := I.injective cr c
      subst y b
      exact ⟨(mid.positions x).mpr ⟨γ,gj,k,kw,cx⟩,
        (d.ladder.height.mem (d.cuts j jw).1).transitive γ gj a ag⟩
    · rintro y b ⟨r,cr,rt⟩
      have er := (sing r).mp rt
      subst r
      obtain ⟨ey,eb⟩ := kpair_injective_l M cr cv
      subst y b
      exact ⟨γ,gj,k,kw,cx,ag⟩
    · rintro b bt ⟨y,yk,a',cy⟩
      have eb := (sing b).mp bt
      subst b
      have e := (kpair_injective_l M cy cv).1
      subst y
      obtain ⟨r,ri,_,_,cx'⟩ := (lo.positions x).mp yk
      exact gi ((kpair_injective_l M cx cx').1.symm ▸ ri)
  obtain ⟨s,u,su,ut⟩ := dense.dense t inD (pos_ne C inD)
  exact ⟨i,iw,s,u,(rows s u).mpr su,((tail.order u t).mp ut).2.2 v ((sing v).mpr rfl)⟩

include d hi in
theorem support_bound {q : M.Domain} (hq : M.mem q Q) :
    ∃ n, M.mem n w ∧ ∀ v, M.mem v q → ∃ i, M.mem i n ∧ Hit (M:=M) L v i := by
  have hw := d.ladder.omega
  have zf := Z
  obtain ⟨f,fn,sel⟩ := ZFC.uniformize_formula_l I C hitSchema (hitEnv L) (X:=q) (Y:=w)
    (fun v vq => by
      obtain ⟨i,iw,hit⟩ := cell_hit C d hi hq vq
      exact ⟨i,iw,(readHit C L v i).mpr hit⟩)
  obtainₛ T,ran := ⟪ranₛ(f)⟫ via fn
  have sub : M.MemberSubset T w := by
    intro i it
    obtain ⟨_,vi⟩ := (ran i).mp it
    exact fn.output_mem_of_pairMember vi
  have ff : M.IsSetFunctionFromTo I f q T := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro v vq
    obtain ⟨i,_,vi⟩ := fn.2.2 v vq
    exact ⟨i,(ran i).mpr ⟨v,vi⟩,vi⟩
  have ft := ZF.finite_image_l I Z hw ((hi.conditions q).mp hq).1.2 ff (fun i it => by
    obtain ⟨v,vi⟩ := (ran i).mp it
    exact ⟨v,ff.input_mem_of_pairMember vi,vi⟩)
  obtain ⟨n,nw,bound⟩ := ZF.finite_nat_bound_l I Z hw ft sub
  refine ⟨n,nw,?_⟩
  intro v vq
  obtain ⟨i,it,vi⟩ := ff.2.2 v vq
  exact ⟨i,bound i it,(readHit C L v i).mp (sel v i vi)⟩

include d hi in
private theorem meet_row {q i : M.Domain} (hq : M.mem q Q) (iw : M.mem i w) :
    ∃ s, MeetRow (M:=M) L q i s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mid,tail,_,_,dense,rows⟩ := d.rows i iw
  obtain ⟨r,rd,read⟩ := interval_restrict C hi mid tail hq
  obtain ⟨s,t,st,tr⟩ := dense.dense r rd (pos_ne C rd)
  refine ⟨s,t,(rows s t).mpr st,?_⟩
  rintro v vq ⟨b,y,by',vy⟩
  exact ((tail.order t r).mp tr).2.2 v (read v vq
    ⟨y,(dense.domain b y ((rows b y).mp by')).2.1,vy⟩)

include d hi graph in
theorem fold_dense (prod : Fp_product_d Z w A P R) {q : M.Domain} (hq : M.mem q Q) :
    ∃ p y, Entry_d M p y F ∧ Entry_d M y q S := by
  obtain ⟨n,nw,bound⟩ := support_bound C d hi hq
  have iw i (in' : M.mem i n) := (d.ladder.omega.isOrdinal (ZF.modelsKP Z)).transitive n nw i in'
  have total (i) (in' : M.mem i n) : ∃ s, meetSchema.denote (meetEnv L q) i s := by
    obtain ⟨s,ms⟩ := meet_row C d hi hq (iw i in')
    exact ⟨s,(readMeet C L q i s).mpr ms⟩
  obtain ⟨Y,collect⟩ := ZF.collection_exists_d Z meetSchema (meetEnv L q) n total
  obtain ⟨p,fn,chosen⟩ := ZFC.uniformize_formula_l I C meetSchema (meetEnv L q) collect
  have choose i s (is' : M.PairMember I i s p) :=
    (readMeet C L q i s).mp (chosen i s is')
  have fp : Fp_at_d I w A n p := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro i s is'
    obtain ⟨t,st,_⟩ := choose i s is'
    obtain ⟨_,κ,_,_,_,_,_,_,_,_,_,_,_,_,_,ik,_,_,_,space,_,dense,rows⟩ :=
      d.rows i (iw i (fn.input_mem_of_pairMember is'))
    obtain ⟨m,mw,fs⟩ := (space s).mp (dense.domain s t ((rows s t).mp st)).1.1
    exact ⟨κ,m,ik,mw,fs⟩
  obtain ⟨y,py⟩ := fold_total C d hi graph prod ((prod.conditions p).mpr ⟨n,nw,fp⟩)
  obtain ⟨_,yq,fold⟩ := (graph p y).mp py
  refine ⟨p,y,py,(hi.order y q).mpr ⟨yq,hq,?_⟩⟩
  intro v vq
  obtain ⟨i,in',hit⟩ := bound v vq
  obtain ⟨s,_,is'⟩ := fn.2.2 i in'
  obtain ⟨t,st,meet⟩ := choose i s is'
  exact (fold v).mpr ⟨i,s,t,is',st,meet v vq hit⟩

#print axioms support_bound
#print axioms fold_dense

end UltimateL.Intro.WeakCollapse.ProductLevy


