import UltimateL_WoodinGHDiagonalDeadline

/-! Connect the construction of the finite word to the checked local
reply. A finite output list, a system of representatives for the new
addresses, and the resulting local graph are all constructed here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhSliceExtendedWords (w H X q m₀ F₀ A₀ O m F A : M.Domain) : Prop where
  length : M.mem m w
  reps : Fn0_d m H F
  addresses : Fn0_d m X A
  lengthExtends : M.MemberSubset m₀ m
  repsExtend : M.MemberSubset F₀ F
  addressesExtend : M.MemberSubset A₀ A
  commutes : ∀ i f b, Rd_entry_d i f F → Rd_entry_d i b A → Rd_entry_d f b q
  distinct : GhSliceDistinctWord (M:=M) F q
  covers : ∀ b, M.mem b O → ∃ i, M.mem i m ∧ Rd_entry_d i b A

include Z in
theorem gh_slice_extend_address_words {w H X q m₀ F₀ A₀ O : M.Domain}
    (hw : M.IsOmega w) (m₀w : M.mem m₀ w) (f₀ : Fn0_d m₀ H F₀) (a₀ : Fn0_d m₀ X A₀)
    (qf : M.IsSetFunctionFromTo J q H X) (onto : M.IsSetSurjectiveOnto J q H X)
    (old : ∀ i f b, Rd_entry_d i f F₀ → Rd_entry_d i b A₀ → Rd_entry_d f b q)
    (distinct : GhSliceDistinctWord (M:=M) F₀ q)
    (ofin : Finite_d J w O) (ox : M.MemberSubset O X) :
    ∃ m F A, GhSliceExtendedWords (M:=M) w H X q m₀ F₀ A₀ O m F A := by
  obtain ⟨m,F,mw,ff,len,sub,di,cov⟩ := gh_slice_extend_word Z hw m₀w f₀ qf onto distinct ofin ox
  obtainₛ A,af,read := ⟪q ∘ F⟫ using J via (fn0_function_l K ff), qf
  refine ⟨m,F,A,mw,ff,fn0_of_function_l K af,len,sub,?_,?_,di,?_⟩
  · intro p pp
    obtain ⟨i,b,pib⟩ := (fn0_function_l K a₀).1.1 p pp
    have ib : Rd_entry_d i b A₀ := ⟨p,pib,pp⟩
    have im := (a₀.bound_l ib).1
    obtain ⟨f,_,r,rif,rF⟩ := f₀.2.1 i im
    have if' : Rd_entry_d i f F := ⟨r,rif,sub r rF⟩
    obtain ⟨t,tib,tA⟩ := (read i b).mpr ⟨len i im,f,if',old i f b ⟨r,rif,rF⟩ ib⟩
    exact J.unique tib pib ▸ tA
  · intro i f b if' ib
    obtain ⟨_,g,ig,gb⟩ := (read i b).mp ib
    exact ((fn0_function_l K ff).1.2 i g f ig if') ▸ gb
  · intro b bo
    obtain ⟨i,im,f,if',fb⟩ := cov b bo
    exact ⟨i,im,(read i b).mpr ⟨im,f,if',fb⟩⟩

include Z in
private theorem gh_slice_global_read_fixed {G A n X k i j a b : M.Domain}
    (af : Fn0_d n X A) (ia : Rd_entry_d i a A) (jb : Rd_entry_d j b A)
    : GhSliceGlobalAtom (M:=M) A G k i j ↔ GhSliceGlobalRel (M:=M) G k a b := by
  constructor
  · rintro ⟨a',b',R,ia',jb',kr,abr⟩
    have ea := (fn0_function_l K af).1.2 i a' a ia' ia
    have eb := (fn0_function_l K af).1.2 j b' b jb' jb
    exact ⟨R,kr,ea ▸ eb ▸ abr⟩
  · rintro ⟨R,kr,abr⟩
    exact ⟨a,b,R,ia,jb,kr,abr⟩

include Z in
private theorem gh_slice_local_read_fixed {L F n H d k i j f g : M.Domain}
    (ff : Fn0_d n H F) (if' : Rd_entry_d i f F) (jg : Rd_entry_d j g F) :
    GhSliceLocalAtom (M:=M) F L d k i j ↔ ∃ x y,
      Rd_entry_d d x f ∧ Rd_entry_d d y g ∧ GhSliceLocalRel (M:=M) L d k x y := by
  constructor
  · rintro ⟨x,y,p,R,⟨f',if'',dx⟩,⟨g',jg',dy⟩,pr,pr',xy⟩
    have ef := (fn0_function_l K ff).1.2 i f' f if'' if'
    have eg := (fn0_function_l K ff).1.2 j g' g jg' jg
    exact ⟨x,y,ef ▸ dx,eg ▸ dy,p,R,pr,pr',xy⟩
  · rintro ⟨x,y,dx,dy,p,R,pr,pr',xy⟩
    exact ⟨x,y,p,R,⟨f,if',dx⟩,⟨g,jg,dy⟩,pr,pr',xy⟩

include Z in
/-- Given the actual quotient laws for each address and binary relation,
the next word and the legal replies on a common large set are produced by
the proof, not supplied. Ops carries the scheduled finitary operations. -/
theorem gh_slice_reply_after_deadlines {w D U m₀ F₀ A₀ n H κ X YSpace V G L q c a Old Ar Ops : M.Domain}
    (hw : M.IsOmega w) (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (nw : M.mem n w) (m₀w : M.mem m₀ w)
    (f₀ : Fn0_d m₀ H F₀) (a₀ : Fn0_d m₀ X A₀)
    (qf : M.IsSetFunctionFromTo J q H X) (onto : M.IsSetSurjectiveOnto J q H X)
    (old : ∀ i f b, Rd_entry_d i f F₀ → Rd_entry_d i b A₀ → Rd_entry_d f b q)
    (distinct : GhSliceDistinctWord (M:=M) F₀ q)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (vf : Fn0_d D YSpace V)
    (kernel : ∀ f g b v, Rd_entry_d f b q → Rd_entry_d g v q → (b=v ↔ Rp_eq_d κ U f g))
    (domain : ∀ f, M.mem f H → ∃ B, M.mem B U ∧ ∀ d, M.mem d B →
      ∃ Y x, Rd_entry_d d Y V ∧ Rd_entry_d d x f ∧ M.mem x Y)
    (atomic : ∀ k, M.mem k n → ∀ f g b v, Rd_entry_d f b q → Rd_entry_d g v q →
      (GhSliceGlobalRel (M:=M) G k b v ↔ ∃ B, M.mem B U ∧
        ∀ d, M.mem d B → ∃ x y, Rd_entry_d d x f ∧ Rd_entry_d d y g ∧
          GhSliceLocalRel (M:=M) L d k x y))
    (cq : Rd_entry_d c a q)
    (oldRange : ∀ b, M.mem b Old ↔ ∃ i, M.mem i m₀ ∧ Rd_entry_d i b A₀) (ar : Fn0_d n w Ar)
    (ops : M.IsSetFunction J Ops)
    (single : ∀ k O, Rd_entry_d k O Ops → M.IsSetFunction J O)
    (total : ∀ k, M.mem k n → ∀ j, M.mem j w → Rd_entry_d k j Ar →
      ∀ t, Fn0_d j Old t → ∃ O b, Rd_entry_d k O Ops ∧ Rd_entry_d t b O ∧ M.mem b X) :
    ∃ m F A B,
      M.mem m w ∧ Fn0_d m H F ∧ Fn0_d m X A ∧ GhSliceDistinctWord (M:=M) F q ∧
        M.MemberSubset m₀ m ∧ M.MemberSubset F₀ F ∧ M.MemberSubset A₀ A ∧
        (∀ i f b, Rd_entry_d i f F → Rd_entry_d i b A → Rd_entry_d f b q) ∧ M.mem B U ∧
        ∀ d, M.mem d B → ∃ Y h, Rd_entry_d d Y V ∧ GhFiniteDiagonalReply Z n X Y G L d h ∧
          (∀ x b, Rd_entry_d x b h ↔ GhSlicePair (M:=M) m F A d x b) ∧
          (∀ x b, GhSlicePair (M:=M) m₀ F₀ A₀ d x b → Rd_entry_d x b h) ∧
          (∃ x, Rd_entry_d d x c ∧ Rd_entry_d x a h) ∧
          (∀ p b, GhSliceDeadlineJob (M:=M) w n Old Ar p →
            GhSliceDeadlineValue (M:=M) Ops p b → ∃ x, Rd_entry_d x b h) := by
  obtain ⟨R,rf,rr⟩ := gh_slice_finite_range Z hw m₀w a₀
  have eqR : R = Old := Z.1.eq_of_same_members R Old fun b =>
    (rr b).trans ⟨fun h => (oldRange b).mpr h.2,fun ho => by
      obtain ⟨i,im,ib⟩ := (oldRange b).mp ho
      exact ⟨(a₀.bound_l ib).2,i,im,ib⟩⟩
  have ofin : Finite_d J w Old := eqR ▸ rf
  obtain ⟨O,of,read⟩ := gh_slice_deadline_outputs Z hw nw ofin ar ops single total
  obtainₛ Q,ins := ⟪O ∪ {a}⟫
  have qfin := ZF.finite_insert_l J Z hw of ins
  have qx : M.MemberSubset Q X := fun b bq =>
    ((ins b).mp bq).elim (fun bo => ((read b).mp bo).1) (fun e => e.symm ▸ qf.output_mem_of_pairMember cq)
  obtain ⟨m,F,A,W⟩ := gh_slice_extend_address_words Z hw m₀w f₀ a₀ qf onto old distinct qfin qx
  have dom : ∀ i, M.mem i m → ∃ B, M.mem B U ∧ ∀ d, M.mem d B → GhSliceDomainAt (M:=M) V F d i := by
    intro i im
    obtain ⟨f,fh,if'⟩ := W.reps.2.1 i im
    obtain ⟨B,bu,ok⟩ := domain f fh
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨Y,x,dy,dx,xy⟩ := ok d db
    exact ⟨Y,x,dy,⟨f,if',dx⟩,xy⟩
  have atom : ∀ k, M.mem k n → ∀ i, M.mem i m → ∀ j, M.mem j m →
      (GhSliceGlobalAtom (M:=M) A G k i j ↔ ∃ B, M.mem B U ∧
        ∀ d, M.mem d B → GhSliceLocalAtom (M:=M) F L d k i j) := by
    intro k kn i im j jm
    obtain ⟨f,_,if'⟩ := W.reps.2.1 i im
    obtain ⟨g,_,jg⟩ := W.reps.2.1 j jm
    obtain ⟨b,_,ib⟩ := W.addresses.2.1 i im
    obtain ⟨v,_,jv⟩ := W.addresses.2.1 j jm
    exact (gh_slice_global_read_fixed Z W.addresses ib jv).trans
      ((atomic k kn f g b v (W.commutes i f b if' ib) (W.commutes j g v jg jv)).trans
        (exists_congr fun B => and_congr_right fun _ =>
          forall_congr' fun d => imp_congr_right fun _ => (gh_slice_local_read_fixed Z W.reps if' jg).symm))
  obtain ⟨B,bu,reply⟩ := gh_slice_legal_reply_large Z hw ultra nw W.length W.reps W.addresses vf ranks
    W.commutes kernel dom atom W.lengthExtends W.repsExtend W.addressesExtend cq
    (W.covers a ((ins a).mpr (.inr rfl))) (fun b bo => W.covers b ((ins b).mpr (.inl bo)))
  refine ⟨m,F,A,B,W.length,W.reps,W.addresses,W.distinct,W.lengthExtends,
    W.repsExtend,W.addressesExtend,W.commutes,bu,?_⟩
  intro d db
  obtain ⟨Y,h,vy,ok,graph,sub,challenge,outputs⟩ := reply d db
  refine ⟨Y,h,vy,ok,graph,sub,challenge,fun p b job out => outputs b ((read b).mpr ⟨?_,p,job,out⟩)⟩
  obtain ⟨k,kn,j,jw,t,pkt,kj,tf⟩ := job
  obtain ⟨k',t',P,pkt',kp,tb⟩ := out
  obtain ⟨rfl,rfl⟩ := J.injective pkt pkt'
  obtain ⟨R,v,kr,tv,vx⟩ := total k kn j jw kj t tf
  have eq := ops.2 k P R kp kr
  subst R
  exact ((single k P kp).2 t v b tv tb) ▸ vx

#print axioms gh_slice_extend_address_words
#print axioms gh_slice_reply_after_deadlines
end UltimateL.Intro.RankMarker
