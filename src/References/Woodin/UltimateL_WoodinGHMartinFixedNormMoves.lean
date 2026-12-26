import UltimateL_WoodinGHMartinComparisonRank
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons

/-! First-move decomposition keeps the *source ordinal norm* fixed.
In the Martin–Steel argument, the input stem and the index of the
source norm are independent. Strengthening the source norm on
passing to a child would not preserve the equivalence. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
private theorem ms_zero_in {w z : M.Domain} (hw : M.IsOmega w) (zero : ∀ a, ¬ M.mem a z) : M.mem z w := by
  obtain ⟨e,empty,ew⟩ := hw.1.1
  exact (Z.1.eq_of_same_members e z fun a => iff_of_false (empty a) (zero a)) ▸ ew

include Z in
private theorem ms_succ_cut {w p q i j : M.Domain}
    (hw : M.IsOmega w) (pw : M.mem p w) (iw : M.mem i w)
    (pq : M.SuccessorOf q p) (ij : M.SuccessorOf j i) : M.mem j q ↔ M.mem i p := by
  have ord := hw.isOrdinal K
  constructor
  · intro jq
    obtain ⟨q',pq',q'w⟩ := hw.1.2 p pw
    have qw := (pq'.eq Z.1 pq) ▸ q'w
    rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem pw) with rfl|lt|gt
    · exact (KP.mem_irrefl_d K q ((ij.eq Z.1 pq) ▸ jq)).elim
    · exact lt
    · have qi := tree_successor_le_l Z hw iw gt pq
      have qj : M.mem q j := qi.elim (fun eq => eq.symm ▸ ij.predecessor_mem)
        (fun h => (ij q).mpr (.inl h))
      exact (KP.mem_irrefl_d K q ((ord.mem qw).transitive j jq q qj)).elim
  · intro ip
    exact (tree_successor_le_l Z hw pw ip ij).elim (fun eq => eq.symm ▸ pq.predecessor_mem)
      (fun h => (pq j).mpr (.inl h))

private theorem ms_cons_head {z a x y : M.Domain} (c : Cons_d I z a x y) : Rd_entry_d z a y :=
  (c.2 z a).mpr (.inl ⟨rfl,rfl⟩)

private theorem ms_cons_initial {w p q z a x x' y y' : M.Domain}
    (hw : M.IsOmega w) (zero : ∀ k, ¬ M.mem k z) (pw : M.mem p w) (pq : M.SuccessorOf q p)
    (c : Cons_d I z a x y) (c' : Cons_d I z a x' y') :
    Initial (M := M) p x x' → Initial (M := M) q y y' := by
  intro near j jq b jb
  obtain ⟨q',pq',q'w⟩ := hw.1.2 p pw
  have qw := (pq'.eq Z.1 pq) ▸ q'w
  have jw := (hw.isOrdinal K).transitive q qw j jq
  rcases Internal.omega_cases_eq_l K hw zero jw with eq|⟨i,iw,ij⟩
  · subst j
    rcases (c.2 z b).mp jb with ⟨_,rfl⟩|⟨i,_,iz⟩
    · exact ms_cons_head Z c'
    · exact (zero i iz.predecessor_mem).elim
  · exact (c'.successor_l I Z hw zero iw ij).mpr
      (near i ((ms_succ_cut Z hw pw iw pq ij).mp jq) b ((c.successor_l I Z hw zero iw ij).mp jb))

private theorem ms_tail_initial {w p q z a b x x' y y' : M.Domain}
    (hw : M.IsOmega w) (zero : ∀ k, ¬ M.mem k z) (pw : M.mem p w) (pq : M.SuccessorOf q p)
    (c : Cons_d I z a x y) (c' : Cons_d I z b x' y') :
    Initial (M := M) q y y' → Initial (M := M) p x x' := by
  intro near i ip d id'
  have iw := (hw.isOrdinal K).transitive p pw i ip
  obtain ⟨j,ij,_⟩ := hw.1.2 i iw
  exact (c'.successor_l I Z hw zero iw ij).mp
    (near j ((ms_succ_cut Z hw pw iw pq ij).mpr ip) d ((c.successor_l I Z hw zero iw ij).mpr id'))

private theorem ms_cons_tail_unique {w R z a b x y v : M.Domain}
    (real : Baire_d I w R) (zero : ∀ k, ¬ M.mem k z) (xr : M.mem x R) (yr : M.mem y R)
    (c : Cons_d I z a x v) (d : Cons_d I z b y v) : x = y := by
  have xf := (real.2 x).mp xr
  have yf := (real.2 y).mp yr
  refine xf.1.1.eq_of_pairMember_iff Z.1 yf.1.1 (fun i u => ?_)
  by_cases iw : M.mem i w
  · obtain ⟨j,ij,_⟩ := real.1.1.2 i iw
    exact ((c.successor_l I Z real.1 zero iw ij).symm).trans (d.successor_l I Z real.1 zero iw ij)
  · exact iff_of_false (fun h => iw (xf.input_mem_of_pairMember h)) (fun h => iw (yf.input_mem_of_pairMember h))

private set_predicate GhMSMoveRead / ghMSMoveRead_m (R z f i j x y) in M using I :=
  ⟪∃ u ∈ R, ∃ v ∈ R, cons_sat_l(z,i,x,u) ∧ rd_entry0_sat_l(u,v,f) ∧ cons_sat_l(z,j,y,v)⟫

/- Holding the first input move i fixed forces a first response j.
The induced tail map remains nonexpansive, with no fixed value or
monotonicity assumptions on the original payoff ranks. -/
set_option maxHeartbeats 1400000 in
theorem gh_ms_first_move_response {w R z f i : M.Domain}
    (real : Baire_d I w R) (zero : ∀ k, ¬ M.mem k z) (iw : M.mem i w)
    (lips : GhMSNonexpansive Z w R f) :
    ∃ j g, M.mem j w ∧ GhMSNonexpansive Z w R g ∧
      ∀ x y, Rd_entry_d x y g → GhMSMoveRead Z R z f i j x y := by
  have zw := ms_zero_in Z real.1 zero
  obtain ⟨o,zo,ow⟩ := real.1.1.2 z zw
  obtain ⟨a,af,_⟩ := ZF.exists_constantFunction Z I (source := w) zw
  obtain ⟨u,uf,au⟩ := cons_omega_l I Z real.1 zero iw af
  obtain ⟨v,vr,uv⟩ := lips.1.2.2 u ((real.2 u).mpr uf)
  obtain ⟨j,b,jw,_,bv⟩ := tail_omega_l I Z real.1 zero ((real.2 v).mp vr)
  have fixed {x r s} (rr : M.mem r R) (rs : Rd_entry_d r s f) (c : Cons_d I z i x r) : Rd_entry_d z j s := by
    have near : Initial (M := M) o u r := by
      intro k ko d kd
      rcases (zo k).mp ko with kz|eq
      · exact (zero k kz).elim
      · have kz := Z.1.eq_of_same_members k z eq
        subst k
        have di := uf.1.2 z d i kd (ms_cons_head Z au)
        exact di.symm ▸ ms_cons_head Z c
    exact lips.2 o ow u ((real.2 u).mpr uf) r rr v vr s (lips.1.output_mem_of_pairMember rs)
      uv rs near z zo.predecessor_mem j (ms_cons_head Z bv)
  obtainₛ g,gf,read := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSMoveRead(R,z,f,i,j,x,y)⟫ using I
  case total =>
    intro x xr
    obtain ⟨r,rf,c⟩ := cons_omega_l I Z real.1 zero iw ((real.2 x).mp xr)
    have rr := (real.2 r).mpr rf
    obtain ⟨s,sr,rs⟩ := lips.1.2.2 r rr
    obtain ⟨k,y,_,yf,d⟩ := tail_omega_l I Z real.1 zero ((real.2 s).mp sr)
    obtain rfl := ((real.2 s).mp sr).1.2 z k j (ms_cons_head Z d) (fixed rr rs c)
    exact ⟨y,(real.2 y).mpr yf,r,rr,s,sr,c,rs,d⟩
  case unique =>
    rintro x _ y y' ⟨yr,r,_,s,_,c,rs,d⟩ ⟨yr',r',_,s',_,c',r's',d'⟩
    obtain rfl := cons_unique_l I Z.1 c c'
    obtain rfl := lips.1.1.2 _ _ _ rs r's'
    exact ms_cons_tail_unique Z real zero yr yr' d d'
  refine ⟨j,g,jw,⟨gf,?_⟩,fun x y xy => ((read x y).mp xy).2.2⟩
  intro p pw x _ x' _ y _ y' _ xy xy' near
  obtain ⟨r,rr,s,sr,c,rs,d⟩ := ((read x y).mp xy).2.2
  obtain ⟨r',rr',s',sr',c',r's',d'⟩ := ((read x' y').mp xy').2.2
  obtain ⟨q,pq,qw⟩ := real.1.1.2 p pw
  exact ms_tail_initial Z real.1 zero pw pq d d'
    (lips.2 q qw r rr r' rr' s sr s' sr' rs r's' (ms_cons_initial Z real.1 zero pw pq c c' near))


/-- The continued rank table changes only the input cylinder: all its
rows still take values in the same source ordinal alphabet δ. -/
structure GhMSNormSections (w R δ z A C : M.Domain) : Prop where
  rows : ∀ i, M.mem i w → ∃ F, Rd_entry_d i F C
  func : ∀ i F, Rd_entry_d i F C → M.IsSetFunctionFromTo I F R δ
  read : ∀ i F x u a, Rd_entry_d i F C → M.mem x R → Cons_d I z i x u →
    (Rd_entry_d x a F ↔ Rd_entry_d u a A)

private set_predicate GhMSSectionValue / ghMSSectionValue_m (R z a A x α) in M using I :=
  ⟪∃ u ∈ R, cons_sat_l(z,a,x,u) ∧ rd_entry0_sat_l(u,α,A)⟫

private set_predicate GhMSSectionRead / ghMSSectionRead_m (R z a A F) in M using Z :=
  ⟪∀ x ∈ R, ∀ α, rd_entry0_sat_l(x,α,F) ↔ GhMSSectionValue(R,z,a,A,x,α)⟫

/- Form all fixed-first-move sections of the original rank function
as one internal set function. No choice of continuations is needed. -/
set_option maxHeartbeats 1500000 in
theorem gh_ms_norm_sections {w R δ z A : M.Domain} (real : Baire_d I w R)
    (zero : ∀ k, ¬ M.mem k z) (af : M.IsSetFunctionFromTo I A R δ) :
    ∃ C, GhMSNormSections Z w R δ z A C := by
  obtain ⟨Y,Fspace⟩ := ZF.exists_functionSpace Z I R δ
  obtainₛ C,cf,cr := ⟪i ∈ w ↦ F ∈ Y | F ∈ Y ∧ GhMSSectionRead(R,z,i,A,F)⟫ using I
  case total =>
    intro i iw
    obtainₛ (point) F,ff,fr := ⟪x ∈ R ↦ α ∈ δ | GhMSSectionValue(R,z,i,A,x,α)⟫ using I
    case value =>
      intro x xr
      obtain ⟨u,uf,c⟩ := cons_omega_l I Z real.1 zero iw ((real.2 x).mp xr)
      have ur := (real.2 u).mpr uf
      obtain ⟨α,aδ,uα⟩ := af.2.2 u ur
      refine ⟨α,aδ,⟨u,ur,c,uα⟩,?_⟩
      rintro β ⟨v,_,d,vβ⟩
      exact af.1.2 _ _ _ (cons_unique_l I Z.1 c d ▸ uα) vβ
    exact ⟨F,(Fspace F).mpr ff,fun x xr a => (fr x a).trans (and_iff_right xr)⟩
  case unique =>
    rintro i _ F G ⟨fy,fr⟩ ⟨gy,gr⟩
    have ff := (Fspace F).mp fy
    have gf := (Fspace G).mp gy
    refine ff.1.1.eq_of_pairMember_iff Z.1 gf.1.1 (fun x α => ?_)
    by_cases xr : M.mem x R
    · exact (fr x xr α).trans (gr x xr α).symm
    · exact iff_of_false (fun h => xr (ff.input_mem_of_pairMember h)) (fun h => xr (gf.input_mem_of_pairMember h))
  refine ⟨C,⟨fun i iw => (cf.2.2 i iw).imp (fun _ h => h.2),
    fun i F iF => (Fspace F).mp ((cr i F).mp iF).2.1,?_⟩⟩
  intro i F x u a iF xr c
  have fw := (Fspace F).mp ((cr i F).mp iF).2.1
  have rr := ((cr i F).mp iF).2.2
  constructor
  · intro xa
    obtain ⟨v,_,d,va⟩ := (rr x (fw.input_mem_of_pairMember xa) a).mp xa
    exact cons_unique_l I Z.1 d c ▸ va
  · intro ua
    exact (rr x xr a).mpr ⟨u,af.input_mem_of_pairMember ua,c,ua⟩


private set_predicate GhMSMoveChoice / ghMSMoveChoice_m (w R Y S T i c) in M using Z, Z.1 :=
  ⟪∃ j ∈ w, ∃ g ∈ Y, kpair0_sat_l(c,j,g) ∧ GhMSNonexpansive(w,R,g) ∧
    ∃ A B, rd_entry0_sat_l(i,A,S) ∧ rd_entry0_sat_l(j,B,T) ∧ GhMSWeak(g,A,B)⟫

private set_predicate GhMSGlue / ghMSGlue_m (R z E x y) in M using I :=
  ⟪∃ i j c g, ∃ a ∈ R, ∃ b ∈ R, cons_sat_l(z,i,a,x) ∧ rd_entry0_sat_l(i,c,E) ∧
    kpair0_sat_l(c,j,g) ∧ rd_entry0_sat_l(a,b,g) ∧ cons_sat_l(z,j,b,y)⟫

/- Conversely, select one response digit and its nonexpansive tail
comparison for each possible input digit and glue them as a single
native nonexpansive map. DC only selects this actual countable family. -/
set_option maxHeartbeats 2300000 in
theorem gh_ms_compare_from_first_moves {w R δ z A B S T : M.Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (zero : ∀ k, ¬ M.mem k z)
    (sA : GhMSNormSections Z w R δ z A S) (sB : GhMSNormSections Z w R δ z B T)
    (wins : ∀ i, M.mem i w → ∃ j, M.mem j w ∧ ∃ C D, Rd_entry_d i C S ∧ Rd_entry_d j D T ∧
      GhMSCompare Z w R C D) : GhMSCompare Z w R A B := by
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z I R R
  obtainₛ P,prod := ⟪w × Y⟫ using I
  obtainₛ W,un := ⟪w ∪ P⟫
  obtainₛ U,_rel,rd := ⟪i,c ∈ W | GhMSMoveChoice(w,R,Y,S,T,i,c)⟫ using I
  have full i (iw : M.mem i w) : ∃ c, M.mem c P ∧ Rd_entry_d i c U := by
    obtain ⟨j,jw,C,D,iC,jD,g,lip,pass⟩ := wins i iw
    obtain ⟨c,jg⟩ := I.total j g
    have gy := (space g).mpr lip.1
    have cP := (prod c).mpr ⟨j,jw,g,gy,jg⟩
    exact ⟨c,cP,(rd i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cP),j,jw,g,gy,jg,lip,C,D,iC,jD,pass⟩⟩
  obtain ⟨E,ef,sel⟩ := dc_uniformize_l Z real.1 dc full
  have spec {i c} (ic : Rd_entry_d i c E) : GhMSMoveChoice Z w R Y S T i c :=
    ((rd i c).mp (sel i c ic)).2.2
  have known {i c j g} (ic : Rd_entry_d i c E) (jg : KPair_d M c j g) :
      GhMSNonexpansive Z w R g ∧ ∃ C D, Rd_entry_d i C S ∧ Rd_entry_d j D T ∧ GhMSWeak g C D := by
    obtain ⟨j',_,g',_,p,lip,next⟩ := spec ic
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p jg
    exact ⟨lip,next⟩
  obtainₛ F,ff,read := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSGlue(R,z,E,x,y)⟫ using I
  case total =>
    intro x xr
    obtain ⟨i,a,iw,af,cx⟩ := tail_omega_l I Z real.1 zero ((real.2 x).mp xr)
    obtain ⟨c,_,ic⟩ := ef.2.1 i iw
    obtain ⟨j,jw,g,_,p,lip,_⟩ := spec ic
    have ar := (real.2 a).mpr af
    obtain ⟨b,br,ab⟩ := lip.1.2.2 a ar
    obtain ⟨y,yf,cy⟩ := cons_omega_l I Z real.1 zero jw ((real.2 b).mp br)
    exact ⟨y,(real.2 y).mpr yf,i,j,c,g,a,ar,b,br,cx,ic,p,ab,cy⟩
  case unique =>
    rintro x xr y y' ⟨_,i,j,c,g,a,ar,b,_,cx,ic,p,ab,cy⟩ ⟨_,i',j',c',g',a',ar',b',_,cx',i'c',p',a'b',cy'⟩
    obtain rfl := ((real.2 x).mp xr).1.2 z i i' (ms_cons_head Z cx) (ms_cons_head Z cx')
    obtain rfl := (fn0_function_l K ef).1.2 _ _ _ ic i'c'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    obtain rfl := ms_cons_tail_unique Z real zero ar ar' cx cx'
    obtain rfl := (known ic p).1.1.1.2 _ _ _ ab a'b'
    exact cons_unique_l I Z.1 cy cy'
  refine ⟨F,⟨ff,?_⟩,?_⟩
  · intro q qw x _ x' _ y _ y' _ xy x'y' near
    by_cases nonempty : ∃ k, M.mem k q
    · obtain ⟨p,pw,pq⟩ := real.1.exists_predecessor_of_mem_of_nonempty Z qw nonempty
      have zq := Structure.IsOrdinal.empty_mem_of_nonempty K ((real.1.isOrdinal K).mem qw) nonempty zero
      obtain ⟨_,_,i,j,c,g,a,ar,b,br,cx,ic,jg,ab,cy⟩ := (read x y).mp xy
      obtain ⟨_,_,i',j',c',g',a',ar',b',br',cx',i'c',j'g',a'b',cy'⟩ := (read x' y').mp x'y'
      obtain rfl := ((real.2 x').mp (ff.input_mem_of_pairMember x'y')).1.2 z i i'
        (near z zq i (ms_cons_head Z cx)) (ms_cons_head Z cx')
      obtain rfl := (fn0_function_l K ef).1.2 _ _ _ ic i'c'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M jg j'g'
      have ap := ms_tail_initial Z real.1 zero pw pq cx cx' near
      have bp := (known ic jg).1.2 p pw a ar a' ar' b br b' br' ab a'b' ap
      exact ms_cons_initial Z real.1 zero pw pq cy cy' bp
    · exact fun k kq => (nonempty ⟨k,kq⟩).elim
  · intro x y α β xy xα yβ
    obtain ⟨_,_,i,j,c,g,a,ar,b,br,cx,ic,jg,ab,cy⟩ := (read x y).mp xy
    obtain ⟨_,C,D,iC,jD,pass⟩ := known ic jg
    exact pass a b α β ab ((sA.read i C a x α iC ar cx).mpr xα)
      ((sB.read j D b y β jD br cy).mpr yβ)

/- The first-move equation used in the fixed-norm two-index variant.
The two resulting sections still compare the **same** source norm,
not the stronger norm indexed by the enlarged stem. -/
set_option maxHeartbeats 1600000 in
theorem gh_ms_compare_first_moves {w R δ z A B S T : M.Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (zero : ∀ k, ¬ M.mem k z)
    (sA : GhMSNormSections Z w R δ z A S) (sB : GhMSNormSections Z w R δ z B T) :
    GhMSCompare Z w R A B ↔ ∀ i, M.mem i w → ∃ j, M.mem j w ∧ ∃ C D,
      Rd_entry_d i C S ∧ Rd_entry_d j D T ∧ GhMSCompare Z w R C D := by
  refine ⟨?_,gh_ms_compare_from_first_moves Z real dc zero sA sB⟩
  rintro ⟨f,lip,cmp⟩ i iw
  obtain ⟨j,g,jw,gl,read⟩ := gh_ms_first_move_response Z real zero iw lip
  obtain ⟨C,iC⟩ := sA.rows i iw
  obtain ⟨D,jD⟩ := sB.rows j jw
  refine ⟨j,jw,C,D,iC,jD,g,gl,?_⟩
  intro x y α β xy xα yβ
  obtain ⟨u,_,v,_,c,uv,d⟩ := read x y xy
  exact cmp u v α β uv
    ((sA.read i C x u α iC (gl.1.input_mem_of_pairMember xy) c).mp xα)
    ((sB.read j D y v β jD (gl.1.output_mem_of_pairMember xy) d).mp yβ)

#print axioms gh_ms_first_move_response
#print axioms gh_ms_norm_sections
#print axioms gh_ms_compare_from_first_moves
private set_predicate MSPrependReply / msPrependReply_m (R z a f x y) in M using I :=
  ⟪∃ u ∈ R, cons_sat_l(z,a,x,u) ∧ rd_entry0_sat_l(u,y,f)⟫

/- Prepending the actual stem digit turns a nonexpansive comparison
response into one internal move of delay. The graph is an actual
function on the Baire set, not an externally chosen infinite play. -/
set_option maxHeartbeats 1000000 in
theorem gh_ms_prepend_response {w R z a f : M.Domain}
    (real : Baire_d I w R) (zero : ∀ c, ¬ M.mem c z)
    (aw : M.mem a w) (lip : GhMSNonexpansive Z w R f) :
    ∃ D, M.IsSetFunctionFromTo I D R R ∧
      (∀ x y, Rd_entry_d x y D ↔ M.mem x R ∧
        ∃ u, M.mem u R ∧ Cons_d I z a x u ∧ Rd_entry_d u y f) ∧
      ∀ p q x x' y y', M.mem p w → M.SuccessorOf q p →
        Rd_entry_d x y D → Rd_entry_d x' y' D → Initial (M:=M) p x x' → Initial (M:=M) q y y' := by
  obtainₛ (point) D,df,read := ⟪x ∈ R ↦ y ∈ R | MSPrependReply(R,z,a,f,x,y)⟫ using I
  case value =>
    intro x xr
    obtain ⟨u,uf,c⟩ := cons_omega_l I Z real.1 zero aw ((real.2 x).mp xr)
    have ur := (real.2 u).mpr uf
    obtain ⟨y,yr,uy⟩ := lip.1.2.2 u ur
    refine ⟨y,yr,⟨u,ur,c,uy⟩,?_⟩
    rintro b ⟨v,_,vc,vb⟩
    have eq : u = v := cons_unique_l I Z.1 c vc
    exact lip.1.1.2 _ _ _ uy (eq.symm ▸ vb)
  refine ⟨D,df,read,?_⟩
  intro p q x x' y y' pw pq xy xy' near
  obtain ⟨q',pq',q'w⟩ := real.1.1.2 p pw
  have qw := (pq'.eq Z.1 pq) ▸ q'w
  obtain ⟨xr,u,ur,c,uy⟩ := (read x y).mp xy
  obtain ⟨xr',v,vr,vc,vy'⟩ := (read x' y').mp xy'
  exact lip.2 q qw u ur v vr y (df.output_mem_of_pairMember xy) y' (df.output_mem_of_pairMember xy') uy vy' (ms_cons_initial Z real.1 zero pw pq c vc near)

#print axioms gh_ms_prepend_response
#print axioms gh_ms_compare_first_moves
end UltimateL.Intro.RankMarker
