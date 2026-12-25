import UltimateL_Woodin44NormCompiledColumns

/-! Actual reconstructed-column branches, not just the projection.
The original least anchors remain exactly the least anchors after
the compiler. Equality of any two realized prefixes is invariant. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem anchor_digits {w R E κ θ Q Q' U U' B B' i c d : M.Domain}
    (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (old : AnchorWords Z w R E Q U B) (new : AnchorWords Z w R E Q' U' B')
    (a : AnchorDigit E B B' i c d) : ∃ z h z' h', KPair_d M c z h ∧ KPair_d M d z' h' := by
  obtain ⟨x,_,q,q',xq,xq',ic,id⟩ := a
  obtain ⟨z,_,h,_,ch⟩ := (pr c).mp ((old.typ _ _ xq).output_mem_of_pairMember ic)
  obtain ⟨z',_,h',_,dh⟩ := (pr' d).mp ((new.typ _ _ xq').output_mem_of_pairMember id)
  exact ⟨z,h,z',h',ch,dh⟩

theorem anchor_letters_agree {w R E κ θ Q Q' U U' B B' i c d a b : M.Domain}
    (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (old : AnchorWords Z w R E Q U B) (new : AnchorWords Z w R E Q' U' B')
    (col : ColumnAgreement (N:=M) E B B') (one : AnchorDigit E B B' i c d)
    (two : AnchorDigit E B B' i a b) : c=a ↔ d=b := by
  obtain ⟨x,h,u,k,ch,dk⟩ := anchor_digits Z pr pr' old new one
  obtain ⟨y,h',v,k',ah,bk⟩ := anchor_digits Z pr pr' old new two
  obtain ⟨rfl,rfl,eq,_⟩ := col _ _ _ _ _ _ _ _ _ _ _ _ _ one two ch ah dk bk
  constructor
  · rintro rfl
    obtain ⟨rfl,rfl⟩ := I.injective ch ah
    obtain rfl := eq.mp rfl
    exact I.unique dk bk
  · rintro rfl
    obtain ⟨rfl,rfl⟩ := I.injective dk bk
    obtain rfl := eq.mpr rfl
    exact I.unique ch ah

theorem normalized_anchor_is_leftmost {w R E κ θ Q Q' F F' U U' B B' T T' x q' : M.Domain}
    (hw : M.IsOmega w) (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (fs : Fseq_space_d I w Q F) (fs' : Fseq_space_d I w Q' F')
    (old : AnchorWords Z w R E Q U B) (new : AnchorWords Z w R E Q' U' B')
    (least : ∀ x q, Rd_entry_d x q B → GhChartLeftmost Z w Q F T x q)
    (tree : GhNormTree (M:=M) F' B' T') (col : ColumnAgreement (N:=M) E B B')
    (xq' : Rd_entry_d x q' B') : GhChartLeftmost Z w Q' F' T' x q' := by
  have xE := new.fn.input_mem_of_pairMember xq'
  obtain ⟨q,_,xq⟩ := old.fn.2.2 x xE
  have l := least _ _ xq
  have anchor {i c d} (ic : Rd_entry_d i c q) (id : Rd_entry_d i d q') :
      AnchorDigit E B B' i c d := ⟨x,xE,q,q',xq,xq',ic,id⟩
  have eqv := fun {i c d a b} => @anchor_letters_agree _ Z w R E κ θ Q Q' U U' B B' i c d a b pr pr' old new col
  refine ⟨⟨new.typ _ _ xq',fun t tf ts => (tree t).mpr ⟨tf,x,q',xq',ts⟩,new.left _ _ xq'⟩,?_⟩
  intro n nw dig v' β' nv' v'β p' path prior u' γ' nu' u'γ lt
  obtain ⟨p,pb,link⟩ := normalized_branch_pulls_back Z hw fs fs' old new tree
    (fun t b h => (least _ _ h).1.2.1) (fun _ _ _ _ g g' => (eqv g g').mpr rfl) path
  obtain ⟨u,uQ,nu⟩ := pb.1.2.2 n nw
  obtain ⟨v,vQ,nv⟩ := l.1.1.2.2 n nw
  obtain ⟨x₀,_,γ,_,uγ⟩ := (pr u).mp uQ
  obtain ⟨x₁,_,β,_,vβ⟩ := (pr v).mp vQ
  obtain ⟨rfl,rfl,_,order⟩ := col _ _ _ _ _ _ _ _ _ _ _ _ _ (link n u u' nu nu')
    (anchor nv nv') uγ vβ u'γ v'β
  apply l.2 n nw _ v β nv vβ p pb ?_ u γ nu uγ (order.mpr lt)
  intro k kn a ka
  have kw := (hw.isOrdinal K).transitive n nw k kn
  obtain ⟨b,_,kb⟩ := (new.typ _ _ xq').2.2 k kw
  obtain ⟨c,_,kc⟩ := pb.1.2.2 k kw
  exact ((eqv (anchor ka kb) (link k c b kc (prior k kn b kb))).mpr rfl).symm ▸ kc

/-- Given two positive names, literal restrictions of their old least
branches agree iff the corresponding restrictions in the normalized
tree agree, simultaneously at every internal finite length. -/
theorem normalized_prefix_equality {w R E κ θ Q Q' U U' B B' x y q p q' p' n s t s' t' : M.Domain}
    (hw : M.IsOmega w) (pr : M.IsCartesianProduct I Q w κ) (pr' : M.IsCartesianProduct I Q' w θ)
    (old : AnchorWords Z w R E Q U B) (new : AnchorWords Z w R E Q' U' B')
    (col : ColumnAgreement (N:=M) E B B') (nw : M.mem n w)
    (xq : Rd_entry_d x q B) (xq' : Rd_entry_d x q' B') (yp : Rd_entry_d y p B) (yp' : Rd_entry_d y p' B')
    (sq : M.IsRestrictionOf I s q n) (tp : M.IsRestrictionOf I t p n)
    (sq' : M.IsRestrictionOf I s' q' n) (tp' : M.IsRestrictionOf I t' p' n) :
    s=t ↔ s'=t' := by
  have sub := (hw.isOrdinal K).transitive.memberSubset nw
  have eqv {i a b c d} (qa : Rd_entry_d i a q) (qb : Rd_entry_d i b q')
      (pc : Rd_entry_d i c p) (pd : Rd_entry_d i d p') : a=c ↔ b=d :=
    anchor_letters_agree Z pr pr' old new col
      ⟨x,old.fn.input_mem_of_pairMember xq,q,q',xq,xq',qa,qb⟩
      ⟨y,old.fn.input_mem_of_pairMember yp,p,p',yp,yp',pc,pd⟩
  have same {i} (hin : M.mem i n) : (∀ a, Rd_entry_d i a q ↔ Rd_entry_d i a p) ↔
      (∀ b, Rd_entry_d i b q' ↔ Rd_entry_d i b p') := by
    have iw := sub i hin
    obtain ⟨a,_,qa⟩ := (old.typ _ _ xq).2.2 i iw
    obtain ⟨c,_,pc⟩ := (old.typ _ _ yp).2.2 i iw
    obtain ⟨b,_,qb⟩ := (new.typ _ _ xq').2.2 i iw
    obtain ⟨d,_,pd⟩ := (new.typ _ _ yp').2.2 i iw
    constructor
    · intro o
      have ac := (old.typ _ _ yp).1.2 i a c ((o a).mp qa) pc
      obtain rfl := (eqv qa qb pc pd).mp ac
      intro e
      exact ⟨fun h => (new.typ _ _ xq').1.2 i b e qb h ▸ pd,
        fun h => (new.typ _ _ yp').1.2 i b e pd h ▸ qb⟩
    · intro o
      have bd := (new.typ _ _ yp').1.2 i b d ((o b).mp qb) pd
      obtain rfl := (eqv qa qb pc pd).mpr bd
      intro e
      exact ⟨fun h => (old.typ _ _ xq).1.2 i a e qa h ▸ pc,
        fun h => (old.typ _ _ yp).1.2 i a e pc h ▸ qa⟩
  constructor
  · intro eq
    apply (sq'.isSetFunctionFromTo (new.typ _ _ xq') sub).1.1.eq_of_pairMember_iff Z.1
      (tp'.isSetFunctionFromTo (new.typ _ _ yp') sub).1.1
    intro i b
    rw [sq'.2,tp'.2]
    exact and_congr_right fun iN => ((same iN).mp (fun a => by
      have e : Rd_entry_d i a s ↔ Rd_entry_d i a t := eq ▸ Iff.rfl
      exact ⟨fun h => ((tp.2 i a).mp (e.mp ((sq.2 i a).mpr ⟨iN,h⟩))).2, fun h => ((sq.2 i a).mp (e.mpr ((tp.2 i a).mpr ⟨iN,h⟩))).2⟩)) b
  · intro eq
    apply (sq.isSetFunctionFromTo (old.typ _ _ xq) sub).1.1.eq_of_pairMember_iff Z.1
      (tp.isSetFunctionFromTo (old.typ _ _ yp) sub).1.1
    intro i a
    rw [sq.2,tp.2]
    exact and_congr_right fun iN => ((same iN).mpr (fun b => by
      have e : Rd_entry_d i b s' ↔ Rd_entry_d i b t' := eq ▸ Iff.rfl
      exact ⟨fun h => ((tp'.2 i b).mp (e.mp ((sq'.2 i b).mpr ⟨iN,h⟩))).2, fun h => ((sq'.2 i b).mp (e.mpr ((tp'.2 i b).mpr ⟨iN,h⟩))).2⟩)) a

#print axioms anchor_letters_agree
#print axioms normalized_anchor_is_leftmost
#print axioms normalized_prefix_equality
end UltimateL.Intro.RankMarker
