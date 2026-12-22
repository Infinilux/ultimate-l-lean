import UltimateL_InternalPredicates
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # Lifting truth for all internal formulas

The tag for the original predicate is ω itself. Every formula code is
a Kuratowski pair, so it is disjoint from this tag. Only the tag and
individual variable indices need to be fixed by the embedding.
-/
namespace UltimateL.Sealing.InternalRows
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w δ X Y c d A B R S E K U V j F n : M.Domain}

structure Table (Z : M.Models ZF) (w X A c R E U : M.Domain) : Prop where
  model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R
  env : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E w X
  small : M.MemberSubset E X
  sub : M.MemberSubset U X
  tag : ∀ x, M.mem x X → (Rd_entry_d w x U ↔ M.mem x A)
  low : ∀ {n F r q}, Sformula_d (kp_pair_l (ZF.modelsKP Z)) w q n F r → M.mem q X
  truth : ∀ {n F r q f}, Sformula_d (kp_pair_l (ZF.modelsKP Z)) w q n F r → M.mem f E →
    (Rd_entry_d q f U ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) w c q f)

theorem make_table (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (rank : V_d I δ X) (sa : M.MemberSubset A X) :
    ∃ c R E U, Table Z w X A c R E U := by
  have wx := ZF.v_ordinal_mem_l I Z rank wd
  have tr := v_transitive_l I rank
  obtain ⟨c,R,src⟩ := spred_exists_l I Z ⟨w,wx⟩ sa
  obtain ⟨C,codes⟩ := scode_exists_l I Z hw
  have cx := scode_rank_mem_l Z hw reg.isLimitOrdinal rank wx codes
  obtainₛ E,space := ⟪w ⟶ X⟫ using I
  obtainₛ idw,bj := ⟪idₛ(w)⟫ using I
  have ex : M.MemberSubset E X := by
    intro f hf
    obtain ⟨_,_,_,h⟩ := ZF.v_small_function_l Z reg wd ⟨idw,bj.1⟩ wx rank ((space f).mp hf)
    exact h
  obtainₛ U,law := ⟪p ∈ X | ∃ q f, kpair0_sat_l(p,q,f) ∧
    ((q = w ∧ f ∈ A) ∨ (q ∈ C ∧ f ∈ E ∧ satisfies_sat_l(w,c,q,f)))⟫
  have disj : ¬ M.mem w C := by
    intro h
    obtain ⟨_,_,_,pair,_⟩ := (codes w).mp h
    exact KPair_d.not_transitive_l M (KP.mem_irrefl_d (ZF.modelsKP Z)) pair
      (hw.isOrdinal (ZF.modelsKP Z)).transitive
  have read q f (qx : M.mem q X) (fx : M.mem f X) : Rd_entry_d q f U ↔
      (q = w ∧ M.mem f A) ∨ (M.mem q C ∧ M.mem f E ∧ Satisfies_d I w c q f) := by
    constructor
    · rintro ⟨p,hp,pu⟩
      obtain ⟨_,q',f',hp',h⟩ := (law p).mp pu
      obtain ⟨rfl,rfl⟩ := I.injective hp hp'
      exact h
    · intro h
      obtain ⟨p,hp⟩ := I.total q f
      exact ⟨p,hp,(law p).mpr ⟨ZF.v_kpair_mem_l Z reg.isLimitOrdinal rank qx fx hp,q,f,hp,h⟩⟩
  refine ⟨c,R,E,U,src,space,ex,fun p hp => ((law p).mp hp).1,?_,?_,?_⟩
  · intro x hx
    rw [read w x wx hx]
    exact ⟨fun h => h.elim And.right (fun h' => (disj h'.1).elim),fun h => .inl ⟨rfl,h⟩⟩
  · intro n F r q h
    exact tr C cx q ((codes q).mpr ⟨n,F,r,h⟩)
  · intro n F r q f h hf
    have qc := (codes q).mpr ⟨n,F,r,h⟩
    rw [read q f (tr C cx q qc) (ex f hf)]
    exact ⟨fun h => h.elim (fun h' => (disj (h'.1 ▸ qc)).elim) (fun h' => h'.2.2),
      fun h => .inr ⟨qc,hf,h⟩⟩

theorem Table.row (t : Table Z w X A c R E U)
    (prog : Sfm_d I w n F) {r q f} (rn : M.mem r n) (qr : KPair_d M q F r)
    (hf : M.mem f E) : Rd_entry_d q f U ↔ Ssat_d I X R E F n r f :=
  (t.truth ⟨qr,prog,rn⟩ hf).trans (satisfies_decode_l I Z.1 t.model.1 ⟨qr,prog,rn⟩ t.env)


theorem Table.clauses (t : Table Z w X A c R E U) (dst : Spred_d I d Y B S)
    (tag : ∀ x, M.mem x Y → (Rd_entry_d w x V ↔ M.mem x B))
    (env : M.IsFunctionSpace I K w Y) (hj : M.IsSetInjectionFromTo I j X Y)
    (ww : Rd_entry_d w w j) (fix : ∀ i, M.mem i w → Rd_entry_d i i j)
    (pull : Transfer Z w X Y U V E K j w) (prog : Sfm_d I w n F) :
    Clauses Z w Y S j V K n F := by
  obtain ⟨H,hH⟩ := seval_exists_l I Z X R E F prog.2.1.1
  have names r (rn : M.mem r n) : ∃ p, Row M F j r p := by
    obtain ⟨q,hq⟩ := I.total F r
    obtain ⟨p,_,qp⟩ := hj.1.2.2 q (t.low ⟨hq,prog,rn⟩)
    exact ⟨p,q,hq,qp⟩
  have update f (hf : M.mem f E) i (hi : M.mem i w) x (hx : M.mem x X) :
      ∃ g : {a // M.mem a X}, M.mem g.val E ∧ Senv_update_d I f i x g.val := by
    obtain ⟨g,up,fg⟩ := senv_update_exists_l I Z ((t.env _).mp hf) hi hx
    have ge := (t.env _).mpr fg
    exact ⟨⟨g,t.small _ ge⟩,ge,up⟩
  refine ⟨names,?_,?_,?_,?_,?_⟩
  · intro f fy fk i hi x hx
    have h := pull.test .write w i w w i w ww (fix i hi) ww
      (fun f hf x => update f.val hf i hi x.val x.property)
    obtain ⟨g,_,up⟩ := h ⟨f,fy⟩ fk ⟨x,hx⟩
    exact ⟨g.val,g.property,up⟩
  · rintro r a i k p f x y rn ra op ⟨q,qr,qp⟩ fy fk ix ky
    have hi : M.mem i w ∧ M.mem k w := (prog.2.2 r a ra).refs_l I (ZF.modelsKP Z) op
    have go : Check Z X U E w q i k .rel := by
      intro f fe x y fx gy
      rw [t.row Z prog rn qr fe,ssat_rel_l I Z prog hH ra op t.env fe fx gy,
        t.model.2.2 x.val y.val,t.tag _ x.property]
      exact and_iff_right x.property |>.trans (and_iff_right y.property)
    have h := pull.test .rel q i k p i k qp (fix i hi.1) (fix k hi.2) go
    have hx := ((env f).mp fk).output_mem_of_pairMember ix
    have hy := ((env f).mp fk).output_mem_of_pairMember ky
    exact (h ⟨f,fy⟩ fk ⟨x,hx⟩ ⟨y,hy⟩ ix ky).trans
      ((or_congr Iff.rfl (and_congr Iff.rfl (tag x hx))).trans
        ((and_iff_right hy).symm.trans ((and_iff_right hx).symm.trans (dst.2.2 x y).symm)))
  · rintro r a i k p f x y rn ra op ⟨q,qr,qp⟩ fy fk ix ky
    have hi : M.mem i w ∧ M.mem k w := (prog.2.2 r a ra).refs_l I (ZF.modelsKP Z) op
    have go : Check Z X U E w q i k .equal := by
      intro f fe x y fx gy
      exact (t.row Z prog rn qr fe).trans (ssat_eq_l I Z prog hH ra op t.env fe fx gy)
    have h := pull.test .equal q i k p i k qp (fix i hi.1) (fix k hi.2) go
    exact h ⟨f,fy⟩ fk ⟨x,((env f).mp fk).output_mem_of_pairMember ix⟩
      ⟨y,((env f).mp fk).output_mem_of_pairMember ky⟩ ix ky
  · rintro r a i k p u v f rn ra op ⟨q,qr,qp⟩ ⟨b,bi,bu⟩ ⟨l,lk,lv⟩ fy fk
    obtain ⟨hi,hk⟩ := (prog.2.2 r a ra).refs_l I (ZF.modelsKP Z) op
    have go : Check Z X U E w q b l .nor := by
      intro f fe
      exact (t.row Z prog rn qr fe).trans ((ssat_nor_l I Z prog hH ra op fe).trans
        (not_congr (or_congr (t.row Z prog (prog.2.1.1.transitive _ rn _ hi) bi fe)
          (t.row Z prog (prog.2.1.1.transitive _ rn _ hk) lk fe))).symm)
    exact pull.test .nor q b l p u v qp bu lv go ⟨f,fy⟩ fk
  · rintro r a i k p v f rn ra op ⟨q,qr,qp⟩ ⟨l,lk,lv⟩ fy fk
    obtain ⟨hi,hk⟩ := (prog.2.2 r a ra).refs_l I (ZF.modelsKP Z) op
    have kn := prog.2.1.1.transitive _ rn _ hk
    have go : Check Z X U E w q i l .some := by
      intro f fe
      refine (t.row Z prog rn qr fe).trans ((ssat_exists_l I Z prog hH ra op fe).trans ?_)
      constructor
      · rintro ⟨x,g,hx,up,truth⟩
        have ge := (t.env g).mpr (up.function_l I ((t.env _).mp fe) hi hx)
        exact ⟨⟨x,hx⟩,⟨g,t.small g ge⟩,⟨ge,up⟩,(t.row Z prog kn lk ge).mpr truth⟩
      · rintro ⟨x,g,⟨ge,up⟩,truth⟩
        exact ⟨x.val,g.val,x.property,up,(t.row Z prog kn lk ge).mp truth⟩
    have h := pull.test .some q i l p i v qp (fix i hi) lv go ⟨f,fy⟩ fk
    refine h.trans ?_
    constructor
    · rintro ⟨x,g,⟨_,up⟩,truth⟩
      exact ⟨x.val,g.val,x.property,g.property,up,truth⟩
    · rintro ⟨x,g,hx,gy,up,truth⟩
      have gk := (env _).mpr (up.function_l I ((env _).mp fk) hi hx)
      exact ⟨⟨x,hx⟩,⟨g,gy⟩,⟨gk,up⟩,truth⟩


theorem Table.embedding (t : Table Z w X A c R E U) (dst : Spred_d I d Y B S)
    (tag : ∀ x, M.mem x Y → (Rd_entry_d w x V ↔ M.mem x B))
    (env : M.IsFunctionSpace I K w Y) (hj : M.IsSetInjectionFromTo I j X Y)
    (ww : Rd_entry_d w w j) (fix : ∀ i, M.mem i w → Rd_entry_d i i j)
    (pull : Transfer Z w X Y U V E K j w) (hw : M.IsOmega w) :
    Spred_emb_d I w X A Y B j := by
  obtain ⟨C,codes⟩ := scode_exists_l I Z hw
  refine ⟨c,R,d,S,t.model,dst,hj,C,codes,?_⟩
  intro q f g qc hf hg aligned
  obtain ⟨n,F,r,hq⟩ := (codes q).mp qc
  obtain ⟨p,_,qp⟩ := hj.1.2.2 q (t.low hq)
  have fe := (t.env f).mpr hf
  obtain ⟨g',gy,fg⟩ := hj.1.2.2 f (t.small f fe)
  have gk := pull.assignment f g' fg fe
  have fg' := (env _).mp gk
  have eq : g' = g := by
    apply fg'.1.1.eq_of_pairMember_iff Z.1 hg.1.1
    intro i y
    have value (hi : M.mem i w) : ∃ b, Rd_entry_d i b g' ∧ Rd_entry_d i b g := by
      obtain ⟨x,hx,ix⟩ := hf.2.2 i hi
      obtain ⟨b,_,xb⟩ := hj.1.2.2 x hx
      exact ⟨b,pull.entry i x b f g' hi xb fg ix,aligned i hi x b ix xb⟩
    constructor
    · intro iy
      obtain ⟨b,ib,ib'⟩ := value (fg'.input_mem_of_pairMember iy)
      exact fg'.1.2 i b y ib iy ▸ ib'
    · intro iy
      obtain ⟨b,ib,ib'⟩ := value (hg.input_mem_of_pairMember iy)
      exact hg.1.2 i b y ib' iy ▸ ib
  subst g'
  have laws := t.clauses Z dst tag env hj ww fix pull hq.2.1
  exact (t.truth hq fe).symm.trans ((pull.hit _ _ _ _ qp fg).trans
    ((laws.correct Z hq.2.1 env hq.2.2 q p hq.1 qp g gy gk).trans
      (satisfies_decode_l I Z.1 dst.1 hq env).symm))

/-- Decode the target predicate from the ω section. Agreement on a
limit rank holds for the decoded predicate because that rank contains
the pair of ω with each element of the rank. -/
theorem Table.decode (t : Table Z w X A c R E U)
    (hw : M.IsOmega w) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (sv : M.MemberSubset V Y) (hj : M.IsSetInjectionFromTo I j X Y)
    (ww : Rd_entry_d w w j) (fix : ∀ i, M.mem i w → Rd_entry_d i i j)
    {L W} (lim : M.IsLimitOrdinal L) (rank : V_d I L W)
    (wl : M.mem w L) (wx : M.MemberSubset W X) (wy : M.MemberSubset W Y)
    (agree : ∀ x, M.mem x W → (M.mem x U ↔ M.mem x V))
    (nx : Nonempty {x // M.mem x X}) (ny : Nonempty {y // M.mem y Y})
    (e : (rt_model_l X nx).Domain → (rt_model_l Y ny).Domain)
    (graph : ∀ a, Rd_entry_d a.val (e a).val j)
    (el : ∀ {n} (φ : Pf_formula n), φ.FreeClosed →
      ∀ ρ : Env (pf_expand_l (rt_model_l X nx) (fun a => M.mem a.val U)) n,
      Pf_sat_d ρ φ ↔ Pf_sat_d (@image_env_l
        (pf_expand_l (rt_model_l X nx) (fun a => M.mem a.val U))
        (pf_expand_l (rt_model_l Y ny) (fun a => M.mem a.val V)) e n ρ) φ) :
    ∃ B, Spred_emb_d I w X A Y B j ∧ ∀ x, M.mem x W → (M.mem x A ↔ M.mem x B) := by
  obtainₛ B,law := ⟪x ∈ Y | rd_entry0_sat_l(w,x,V)⟫
  have tag x (xy : M.mem x Y) := ((law x).trans (and_iff_right xy)).symm
  obtain ⟨d,S,dst⟩ := spred_exists_l I Z ⟨w,hj.1.output_mem_of_pairMember ww⟩
    (show M.MemberSubset B Y from fun x h => ((law x).mp h).1)
  obtainₛ K,env := ⟪w ⟶ Y⟫ using I
  have pull := transfer Z tx nx t.sub ty ny sv t.env env hj ww ww fix e graph el
  refine ⟨B,t.embedding Z dst tag env hj ww fix pull hw,fun x xw => ?_⟩
  refine (t.tag x (wx x xw)).symm.trans (Iff.trans ?_ (tag x (wy x xw)))
  exact exists_congr fun p => and_congr_right fun hp =>
    agree p (ZF.v_kpair_mem_l Z lim rank (ZF.v_ordinal_mem_l I Z rank wl) xw hp)

end UltimateL.Sealing.InternalRows
