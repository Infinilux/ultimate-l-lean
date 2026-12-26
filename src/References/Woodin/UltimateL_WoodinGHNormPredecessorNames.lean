import UltimateL_WoodinGHNormMicroTower
import UltimateL_WoodinGHNormSuccessorCover

/-! Every set in the true successor rud(V union {V}) has, in that
successor, a single-valued partial naming by the *predecessor V*. This
does not name V by the reals. Its finite tuples can therefore be used
as codes without assuming that the enclosing set is itself rud-closed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1050000

private set_predicate Four / four_m (V q i a b c) in M :=
  ⟪∃ u ∈ V, ∃ v ∈ V, kpair0_sat_l(q,i,u) ∧ kpair0_sat_l(u,a,v) ∧ kpair0_sat_l(v,b,c)⟫

private theorem four_delta {n} (V q i a b c : Term n) : (four_m V q i a b c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))

include Z in
private theorem name_pair {V a b : M.Domain} (rud : Rd_closed_d V) (av : M.mem a V) (bv : M.mem b V) :
    ∃ p, M.mem p V ∧ KPair_d M p a b := by
  obtain ⟨p,op⟩ := J.total a b
  exact ⟨p,rud .opair a b a av bv av p (rd_opair_value_l Z.1 op),op⟩

private theorem four_unique {V q i a b c i' a' b' c' : M.Domain}
    (l : Four (M:=M) V q i a b c) (r : Four (M:=M) V q i' a' b' c') : i=i' ∧ a=a' ∧ b=b' ∧ c=c' := by
  obtain ⟨u,_,v,_,qu,uv,vc⟩ := l
  obtain ⟨u',_,v',_,qu',uv',vc'⟩ := r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qu qu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M uv uv'
  exact ⟨rfl,rfl,kpair_injective_l M vc vc'⟩

private set_predicate Instruction / instruction_m (w V X F q y) in M using Z.1,K :=
  ⟪∃ i ∈ w, ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ A ∈ X, ∃ B ∈ X, ∃ C ∈ X,
    Four(V,q,i,a,b,c) ∧ rd_entry0_sat_l(a,A,F) ∧ rd_entry0_sat_l(b,B,F) ∧
      rd_entry0_sat_l(c,C,F) ∧ GhPick(i,A,B,C,y)⟫

private theorem instr_delta {n} (w V X F q y : Term n) : (instruction_m w V X F q y).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
  .existsMem _ <| .conj (four_delta ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
  .conj (rd_entry0_delta_l ..) <| .disj (rd_any_delta_l _ _ (fun _=>.conj (num0_delta_l ..) (rd_graph_delta_l ..)))
    (.conj (.neg (rd_any_delta_l _ _ (fun _=>num0_delta_l ..))) (.atom ..))

include Z in
private theorem instr_unique {w V X F q y z : M.Domain} (names : GhNormPartialNames (M:=M) V X F)
    (left : Instruction (M:=M) w V X F q y) (right : Instruction (M:=M) w V X F q z) : y=z := by
  obtain ⟨i,_,a,av,b,bv,c,cv,A,ax,B,bx,C,cx,four,enA,enB,enC,op⟩ := left
  obtain ⟨i',_,a',_,b',_,c',_,A',ax',B',bx',C',cx',four',enA',enB',enC',op'⟩ := right
  obtain ⟨rfl,rfl,rfl,rfl⟩ := four_unique four four'
  obtain rfl := names.unique Z av ax ax' enA enA'
  obtain rfl := names.unique Z bv bx bx' enB enB'
  obtain rfl := names.unique Z cv cx cx' enC enC'
  exact gh_pick_unique Z op op'

private set_predicate Initial / initial_m (V e d q y) in M using Z.1 :=
  ⟪kpair0_sat_l(q,e,y) ∨ (kpair0_sat_l(q,d,e) ∧ Formula.satisfies_extensionalEq_iff_eq(y,V))⟫

variable {w V U A X Y F : M.Domain}
include Z in
private theorem pred_base (hw : M.IsOmega w) (tv : M.TransitiveSet V) (rud : Rd_closed_d V)
    (wv : M.MemberSubset w V) (level : Jh_step_d V U) (base : M.SuccessorOf A V) (au : M.mem A U) :
    ∃ G, M.mem G U ∧ GhNormPartialNames (M:=M) V A G := by
  have vu := (jh_step_spec_l K₁ level).2.2
  have sub := (jh_step_spec_l K₁ level).2.1
  obtain ⟨e,ee,ew⟩ := hw.1.1
  obtain ⟨d,sd,dw⟩ := hw.1.2 e ew
  have ne : e≠d := fun eq=>ee e (eq ▸ sd.predecessor_mem)
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ initial_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .disj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.atom ..)) }
  let ρ : Env M 3 := ⟨fun k=>[V,e,d].get k,fun _=>V⟩
  obtain ⟨G,gu,tab⟩ := gh_norm_successor_binary Z tv level vu au φ ρ
    (Fin.cases vu (Fin.cases (sub e (wv e ew)) (Fin.cases (sub d (wv d dw)) (fun k=>k.elim0))))
  have read {q y} (qv : M.mem q V) (ya : M.mem y A) :
      Rd_entry_d q y G ↔ Initial (M:=M) V e d q y := by
    rw [tab q y qv ya];simp only [φ,schema_eval,initial_sat_l Z];rfl
  refine ⟨G,gu,?_,?_⟩
  · intro y ya
    rcases (base y).mp ya with yv|same
    · obtain ⟨q,qv,p⟩ := name_pair Z rud (wv e ew) yv
      exact ⟨q,qv,(read qv ya).mpr (.inl p)⟩
    · obtain ⟨q,qv,p⟩ := name_pair Z rud (wv d dw) (wv e ew)
      exact ⟨q,qv,(read qv ya).mpr (.inr ⟨p,Z.1.eq_of_same_members _ _ same⟩)⟩
  · intro q qv y ya z za qy qz
    apply (gh_norm_obj_eq Z).mpr
    rcases (read qv ya).mp qy with p|⟨p,eq⟩ <;> rcases (read qv za).mp qz with p'|⟨p',eq'⟩
    · exact (kpair_injective_l M p p').2
    · exact (ne (kpair_injective_l M p p').1).elim
    · exact (ne (kpair_injective_l M p' p).1).elim
    · exact eq.trans eq'.symm

include Z in
private theorem pred_next (hw : M.IsOmega w) (tv : M.TransitiveSet V) (rud : Rd_closed_d V)
    (wv : M.MemberSubset w V) (wu : M.mem w U) (level : Jh_step_d V U) (xx : M.mem X U)
    (yy : M.mem Y U) (step : Rd_step_d X Y) (fu : M.mem F U) (names : GhNormPartialNames (M:=M) V X F) :
    ∃ G, M.mem G U ∧ GhNormPartialNames (M:=M) V Y G := by
  have vu := (jh_step_spec_l K₁ level).2.2
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ instruction_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ instr_delta .. }
  let ρ : Env M 4 := ⟨fun k=>[w,V,X,F].get k,fun _=>V⟩
  obtain ⟨G,gu,tab⟩ := gh_norm_successor_binary Z tv level vu yy φ ρ
    (Fin.cases wu (Fin.cases vu (Fin.cases xx (Fin.cases fu (fun k=>k.elim0)))))
  have read {q y} (qv : M.mem q V) (yy' : M.mem y Y) :
      Rd_entry_d q y G ↔ Instruction (M:=M) w V X F q y := by
    rw [tab q y qv yy'];simp only [φ,schema_eval];apply instruction_sat_l <;> first | exact Z.1 | exact K | exact Z
  refine ⟨G,gu,?_,fun q qv y yY z zY qy qz=>(gh_norm_obj_eq Z).mpr
    (instr_unique Z names ((read qv yY).mp qy) ((read qv zY).mp qz))⟩
  intro y yY
  have make (i A B C) (iw : M.mem i w) (ax : M.mem A X) (bx : M.mem B X) (cx : M.mem C X)
      (op : GhPick (M:=M) i A B C y) : ∃ q, M.mem q V ∧ Rd_entry_d q y G := by
    obtain ⟨a,av,aA⟩ := names.1 A ax
    obtain ⟨b,bv,bB⟩ := names.1 B bx
    obtain ⟨c,cv,cC⟩ := names.1 C cx
    obtain ⟨v,vv,bc⟩ := name_pair Z rud bv cv
    obtain ⟨u,uv,av'⟩ := name_pair Z rud av vv
    obtain ⟨q,qv,iu⟩ := name_pair Z rud (wv i iw) uv
    exact ⟨q,qv,(read qv yY).mpr ⟨i,iw,a,av,b,bv,c,cv,A,ax,B,bx,C,cx,⟨u,uv,v,vv,iu,av',bc⟩,aA,bB,cC,op⟩⟩
  rcases (step y).mp yY with yx|⟨op,A,B,C,ax,bx,cx,go⟩
  · obtain ⟨e,ee,ew⟩ := hw.1.1
    exact make e y y y ew yx yx yx (gh_pick_zero Z ee y y y)
  obtain ⟨i,ni⟩ := num_exists_l K (pc_tag_l op)
  exact make i A B C (num_mem_l Z.1 hw ni) ax bx cx (gh_pick_iff.mpr (.inl ⟨op,ni,go⟩))

include Z in
theorem gh_norm_successor_predecessor_names (hw : M.IsOmega w) (tv : M.TransitiveSet V)
    (rud : Rd_closed_d V) (wv : M.MemberSubset w V) (wu : M.mem w U) (level : Jh_step_d V U)
    (au : M.mem A U) : ∃ G, M.mem G U ∧ GhNormPartialNames (M:=M) V A G := by
  obtain ⟨D,P,Q,t⟩ := gh_norm_jensen_micro_tower Z hw tv level
  obtain ⟨i,Y,iy,ay⟩ := (t.union_eq A).mp au
  let T (j : M.Domain) := ∀ X, Rd_entry_d j X Q → ∃ G, M.mem G U ∧ GhNormPartialNames (M:=M) V X G
  have total j (jw : M.mem j w) : T j := by
    apply hw.induction T ?_ ?_ ?_ j jw
    · obtainₛ B,bb := ⟪j ∈ w | ∀ X, rd_entry0_sat_l(j,X,Q) → ∃ G ∈ U, GhNormPartialNames(V,X,G)⟫
      exact ⟨B,bb⟩
    · intro e ee X ex
      obtain rfl := t.function.1.2 e D X (t.zero e ee) ex
      exact pred_base Z hw tv rud wv level t.base (t.inside e D ex).1
    · intro j jw ih k sk X kx
      obtain ⟨W,_,jw'⟩ := t.function.2.2 j jw
      obtain ⟨F,fu,nf⟩ := ih W jw'
      exact pred_next Z hw tv rud wv wu level (t.inside j W jw').1 (t.inside k X kx).1
        (t.next j k W X sk jw' kx) fu nf
  obtain ⟨G,gu,ng⟩ := total i (t.function.input_mem_of_pairMember iy) Y iy
  have sub := (t.inside i Y iy).2 A ay
  exact ⟨G,gu,fun a aa=>ng.1 a (sub a aa),fun r rv a aa b ba=>ng.2 r rv a (sub a aa) b (sub b ba)⟩

#print axioms gh_norm_successor_predecessor_names
end UltimateL.Intro.RankMarker
