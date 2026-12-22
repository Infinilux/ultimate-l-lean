import UltimateL_CaptureNumeral

namespace UltimateL.CaptureModel


open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω A W c R E n F r i j b d y z f g q t l m G S B X Y T : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

variable (Z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate TupleRead / tupleReadCode (b q g) in M using I :=
  ⟪∀ k ∈ b, ∀ x, Formula.satisfies_orderedPairMem_iff(k,x,g) →
    Formula.satisfies_orderedPairMem_iff(k,x,q)⟫

set_predicate PrefixLoad / prefixLoadCode (ω A R E n F r j b) in M using I :=
  ⟪∃ m G l, Sfm_d(ω,m,G) ∧ l ∈ m ∧ ∀ f ∈ E, ∀ q,
    Formula.satisfies_orderedPairMem_iff(j,q,f) →
    (Ssat_d(A,R,E,G,m,l,f) ↔ ∃ g ∈ E, Senv_tail_d(ω,b,f,g) ∧
      TupleRead(b,q,g) ∧ Ssat_d(A,R,E,F,n,r,g))⟫

theorem unchanged_slot {u x : M.Domain} (upd : Senv_update_d I f i y g) (ne : u ≠ i) :
    M.PairMember I u x f ↔ M.PairMember I u x g := by
  rw [upd.2]
  exact ⟨fun h => .inr ⟨ne,h⟩,fun h => h.elim (fun h => (ne h.1).elim) And.right⟩

include Z in
theorem tail_succ {k s h : M.Domain} (step : M.SuccessorOf s k)
    (hn : M.IsSetFunctionFromTo I h ω A)
    (upd : Senv_update_d I f k y g) (ky : M.PairMember I k y h) :
    Senv_tail_d I ω k g h ↔ Senv_tail_d I ω s f h := by
  have eq (i) : M.mem i s ↔ M.mem i k ∨ i = k := (step i).trans
    (or_congr Iff.rfl ⟨Z.1.eq_of_same_members i k,fun h => h ▸ fun _ => Iff.rfl⟩)
  constructor
  · intro t i iw outside x
    have ne : i ≠ k := fun e => outside ((eq i).mpr (.inr e))
    exact (unchanged_slot I upd ne).trans (t i iw (fun h => outside ((eq i).mpr (.inl h))) x)
  · intro t i iw outside x
    by_cases ik : i = k
    · subst i
      exact (upd.2 k x).trans ⟨fun h => h.elim (fun h => h.2.symm ▸ ky)
        (fun h => (h.1 rfl).elim),fun h => .inl ⟨rfl,hn.1.2 k x y h ky⟩⟩
    · exact (unchanged_slot I upd ik).symm.trans (t i iw (fun h => ((eq i).mp h).elim outside ik) x)

/-- Bind every old slot below b to the corresponding value in the
tuple stored in slot j. The construction uses separation and induction
for the displayed internal predicate, not induction on external syntax. -/
theorem prefix_load (hw : M.IsOmega ω) (wa : Sub M ω A)
    (tr : M.TransitiveSet A) (pred : Spred_d J c A W R)
    (space : M.IsFunctionSpace J E ω A)
    (prog : Sfm_d J ω n F) (root : M.mem r n) (jw : M.mem j ω)
    (bw : M.mem b ω) (jb : ¬ M.mem j b) : PrefixLoad J ω A R E n F r j b := by
  let P := fun x => ¬ M.mem j x → PrefixLoad J ω A R E n F r j x
  apply hw.induction P _ _ _ b bw jb
  · obtainₛ U, h := ⟪x ∈ ω | j ∉ x → PrefixLoad(ω,A,R,E,n,F,r,j,x)⟫ using J
    exact ⟨U,h⟩
  · intro o empty _
    refine ⟨n,F,r,prog,root,fun f fe q _ => ⟨?_,?_⟩⟩
    · exact fun h => ⟨f,fe,fun _ _ _ _ => Iff.rfl,fun k ko => (empty k ko).elim,h⟩
    · rintro ⟨g,ge,tg,_,sat⟩
      have eq : f = g := ((space f).mp fe).1.1.eq_of_pairMember_iff Z.1 ((space g).mp ge).1.1
        (fun i x => ⟨fun hx => (tg i (((space f).mp fe).input_mem_of_pairMember hx) (empty i) x).mp hx,
          fun hx => (tg i (((space g).mp ge).input_mem_of_pairMember hx) (empty i) x).mpr hx⟩)
      exact eq.symm ▸ sat
  · intro k kw ih s step js
    have inside (x) (h : M.mem x k) := (step x).mpr (.inl h)
    have jk : j ≠ k := fun e => js (e.symm ▸ step.predecessor_mem)
    obtain ⟨l,H,t,hH,rt,prev⟩ := ih (fun h => js (inside _ h))
    obtain ⟨m,G,u,add,read⟩ := append_lookup Z hw wa tr pred space hH kw jw
    obtain ⟨v,L,o,both,val⟩ := sfm_and_l J Z hw add.program add.root (add.span _ rt)
    obtain ⟨w,Q,p,last,sat⟩ := sfm_ex_l J Z hw both.program kw both.root
    refine ⟨w,Q,p,last.program,last.root,fun f fe q jq => ?_⟩
    have fn := (space f).mp fe
    have test {y g} (ya : M.mem y A) (upd : Senv_update_d J f k y g) :
        Ssat_d J A R E L v o g ↔ M.PairMember J k y q ∧
          ∃ h, M.mem h E ∧ Senv_tail_d J ω k g h ∧ TupleRead J k q h ∧
            Ssat_d J A R E F n r h := by
      have ge := (space g).mpr (upd.function_l J fn kw ya)
      have jq' := (unchanged_slot J upd jk).mp jq
      have ky := (upd.2 k y).mpr (.inl ⟨rfl,rfl⟩)
      exact (val _ _ _ g ge).trans (and_congr (read g ge y q ky jq')
        ((add.sat_l J Z hH rt _ _ _ g).symm.trans (prev g ge q jq')))
    rw [sat _ _ _ f fe]
    constructor
    · rintro ⟨y,g,ya,upd,hit⟩
      obtain ⟨yq,h,he,tail,read,yes⟩ := (test ya upd).mp hit
      have hn := (space h).mp he
      have ky := (tail k kw (KP.mem_irrefl_d (ZF.modelsKP Z) k) y).mp
        ((upd.2 k y).mpr (.inl ⟨rfl,rfl⟩))
      refine ⟨h,he,(tail_succ J Z step hn upd ky).mp tail,?_,yes⟩
      intro i h' x ix
      rcases (step i).mp h' with h'|h'
      · exact read i h' x ix
      · obtain rfl := Z.1.eq_of_same_members i k h'
        exact (hn.1.2 _ _ _ ky ix) ▸ yq
    · rintro ⟨h,he,tail,read,yes⟩
      have hn := (space h).mp he
      obtain ⟨y,ya,ky⟩ := hn.2.2 k kw
      obtain ⟨g,upd,_⟩ := senv_update_exists_l J Z fn kw ya
      exact ⟨y,g,ya,upd,(test ya upd).mpr ⟨read k step.predecessor_mem y ky,h,he,
        (tail_succ J Z step hn upd ky).mpr tail,fun x hx => read x (inside x hx),yes⟩⟩


/-- Truth of the old root at an assignment that reads the supplied
tuple below b and overwrites slot i with the proposed witness y. -/
set_predicate Query / queryCode (A R E F n r b i y q) in M using I :=
  ⟪∃ g ∈ E, TupleRead(b,q,g) ∧ ∃ h, Senv_update_d(g,i,y,h) ∧ Ssat_d(A,R,E,F,n,r,h)⟫

theorem update_agree {h u : M.Domain}
    (ag : Senv_agree_d I b f g) (fu : Senv_update_d I f i y h) (gu : Senv_update_d I g i y u) :
    Senv_agree_d I b h u := by
  intro a x ab
  rw [fu.2,gu.2,ag a x ab]

include Z in
/-- A valid parameter tuple can be interpreted with any padded
assignment carrying that prefix. -/
theorem query_iff (bw : Sub M b ω) (space : M.IsFunctionSpace I E ω A)
    (prog : Sfm_d I ω n F) (root : M.mem r n) (bound : Sbound_d I F b)
    (iw : M.mem i ω) (ya : M.mem y A)
    (fe : M.mem f E) (read : TupleRead I b q f) (fn : M.IsSetFunction I q) :
    Query I A R E F n r b i y q ↔
      ∃ h, Senv_update_d I f i y h ∧ Ssat_d I A R E F n r h := by
  refine ⟨?_,fun h => ⟨f,fe,read,h⟩⟩
  rintro ⟨g,ge,read',u,gu,sat⟩
  have fg : Senv_agree_d I b f g := by
    intro k x kb
    have kw := bw k kb
    obtain ⟨y,_,ky⟩ := ((space f).mp fe).2.2 k kw
    obtain ⟨z,_,kz⟩ := ((space g).mp ge).2.2 k kw
    exact ⟨fun h => (fn.2 _ _ _ (read' k kb z kz) (read k kb x h)) ▸ kz,
      fun h => (fn.2 _ _ _ (read k kb y ky) (read' k kb x h)) ▸ ky⟩
  obtain ⟨h,fh,hf⟩ := senv_update_exists_l I Z ((space f).mp fe) iw ya
  have ue := (space u).mpr (gu.function_l I ((space g).mp ge) iw ya)
  exact ⟨h,fh,(ssat_agree_l I Z prog bound space root ((space h).mpr hf) ue
    (update_agree I fg fh gu)).mpr sat⟩

/-- Compile the two-input relation Query. This is valid also for
nonstandard input programs and arbitrary (possibly malformed) q. -/
theorem compile_query (hw : M.IsOmega ω) (wa : Sub M ω A)
    (tr : M.TransitiveSet A) (pred : Spred_d J c A W R)
    (space : M.IsFunctionSpace J E ω A)
    (prog : Sfm_d J ω n F) (root : M.mem r n) (iw : M.mem i ω)
    (bw : M.mem b ω) (bound : Sbound_d J F b) :
    ∃ B : Idf_base_m J, B.ω = ω ∧ B.X = A ∧ B.R = R ∧ B.E = E ∧
      B.reads (Query J A R E F n r b i) := by
  obtain ⟨u,v,_,uw,vw,diff,_,iu,bu,uv,_⟩ := idf_slots_l Z hw iw bw
  have ni : u ≠ i := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) i (e ▸ iu)
  have nv : ¬ M.mem v b := by
    intro vb
    have vu := (hw.members_areOrdinals (ZF.modelsKP Z) u uw).transitive b bu v vb
    exact KP.mem_irrefl_d (ZF.modelsKP Z) v
      ((hw.members_areOrdinals (ZF.modelsKP Z) v vw).transitive u uv v vu)
  obtain ⟨p,P,eq,eqread⟩ := sfm_eq_l J Z hw prog iw uw
  obtain ⟨l,H,t,both,val⟩ := sfm_and_l J Z hw eq.program eq.root (eq.span _ root)
  obtain ⟨m,G,s,ex,sat⟩ := sfm_ex_l J Z hw both.program iw both.root
  have test {y g} (ge : M.mem g E) (uy : M.PairMember J u y g) :
      Ssat_d J A R E G m s g ↔ ∃ h, Senv_update_d J g i y h ∧ Ssat_d J A R E F n r h := by
    have fn := (space g).mp ge
    have check {x h} (xa : M.mem x A) (upd : Senv_update_d J g i x h) :
        Ssat_d J A R E H l t h ↔ x = y ∧ Ssat_d J A R E F n r h := by
      have he := (space h).mpr (upd.function_l J fn iw xa)
      exact (val _ _ _ h he).trans (and_congr
        (eqread _ _ _ h x y space he ((upd.2 i x).mpr (.inl ⟨rfl,rfl⟩))
          ((unchanged_slot J upd ni).mp uy))
        (eq.sat_l J Z prog root _ _ _ h).symm)
    rw [sat _ _ _ g ge]
    constructor
    · rintro ⟨x,h,xa,upd,hit⟩
      obtain ⟨rfl,sat⟩ := (check xa upd).mp hit
      exact ⟨h,upd,sat⟩
    · rintro ⟨h,upd,hit⟩
      have ya := fn.output_mem_of_pairMember uy
      exact ⟨y,h,ya,upd,(check ya upd).mpr ⟨rfl,hit⟩⟩
  obtain ⟨a,Q,o,hQ,oroot,load⟩ := prefix_load Z hw wa tr pred space ex.program ex.root vw bw nv
  refine ⟨⟨ω,A,R,E,a,Q,o,u,v,hw,space,hQ,oroot,uw,vw,diff⟩,rfl,rfl,rfl,rfl,?_⟩
  intro f fe y q uy vq
  have nu : ¬ M.mem u b := fun ub => KP.mem_irrefl_d (ZF.modelsKP Z) u
    ((hw.members_areOrdinals (ZF.modelsKP Z) u uw).transitive b bu u ub)
  refine (load f fe q vq).trans ⟨?_,?_⟩
  · rintro ⟨g,ge,tail,read,yes⟩
    exact ⟨g,ge,read,(test ge ((tail u uw nu y).mp uy)).mp yes⟩
  · rintro ⟨g,ge,read,h,gh,yes⟩
    have fn := (space f).mp fe
    have gn := (space g).mp ge
    have ya := fn.output_mem_of_pairMember uy
    obtain ⟨g',gn',ag,tail⟩ := senv_patch_l J Z fn gn (hw.transitive (ZF.modelsKP Z) b bw)
    obtain ⟨h',upd,hn'⟩ := senv_update_exists_l J Z gn' iw ya
    have he := (space h).mpr (gh.function_l J gn iw ya)
    have ok := (ssat_agree_l J Z prog bound space root he ((space h').mpr hn')
      (update_agree J ag gh upd)).mp yes
    exact ⟨g',(space g').mpr gn',tail,fun k kb x hx => read _ kb _ ((ag k x kb).mpr hx),
      (test ((space g').mpr gn') ((tail u uw nu y).mp uy)).mpr ⟨h',upd,ok⟩⟩

end UltimateL.CaptureModel
