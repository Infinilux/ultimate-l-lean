import UltimateL_WoodinGHNormSuccessorSeparation
import UltimateL_WoodinGHBookSelect
import UltimateL_WoodinGHRealSeed

/-! Bounded real names of a single genuine rudimentary step are formed inside
the same Jensen successor. Unused names may be partial. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate GhNormPartialNames / ghNormPartialNames_m (R X F) in M :=
  ⟪(∀ x ∈ X, ∃ r ∈ R, rd_entry0_sat_l(r,x,F)) ∧
    ∀ r ∈ R, ∀ x ∈ X, ∀ y ∈ X, rd_entry0_sat_l(r,x,F) → rd_entry0_sat_l(r,y,F) → GhNormObjEq(x,y)⟫

include Z in
theorem GhNormPartialNames.unique {R X F r x y : M.Domain} (h : GhNormPartialNames (M:=M) R X F)
    (rr : M.mem r R) (xx : M.mem x X) (yx : M.mem y X)
    (rx : Rd_entry_d r x F) (ry : Rd_entry_d r y F) : x=y :=
  (gh_norm_obj_eq Z).mp (h.2 r rr x xx y yx rx ry)

theorem gh_norm_successor_pair_delta {n} (w f g x y c : Term n) : (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem pick_delta {n} (i x y z v : Term n) : (ghPick_m i x y z v).IsDelta0 :=
  .disj (rd_any_delta_l _ _ (fun _=>.conj (num0_delta_l ..) (rd_graph_delta_l ..)))
    (.conj (.neg (rd_any_delta_l _ _ (fun _=>num0_delta_l ..))) (.atom ..))

set_predicate GhNormFourReal / ghNormFourReal_m (w R f g q t a b c) in M :=
  ⟪∃ u ∈ R, ∃ v ∈ R, GhCodePair(w,f,g,t,u,q) ∧ GhCodePair(w,f,g,a,v,u) ∧ GhCodePair(w,f,g,b,c,v)⟫

private theorem four_delta {n} (w R f g q t a b c : Term n) :
    (ghNormFourReal_m w R f g q t a b c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (gh_norm_successor_pair_delta ..) (.conj (gh_norm_successor_pair_delta ..) (gh_norm_successor_pair_delta ..))))

variable {w R f g e V U X Y F : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
include real idx in
private theorem pair' {a b : M.Domain} (ar : M.mem a R) (br : M.mem b R) :
    ∃ c, M.mem c R ∧ GhCodePair w f g a b c := by
  obtain ⟨q,pq⟩ := gh_codePair_exists Z real.1 idx
    (fn0_of_function_l K ((real.2 a).mp ar)) (fn0_of_function_l K ((real.2 b).mp br))
  exact ⟨q,(real.2 q).mpr (fn0_function_l K pq.1),pq⟩

include real idx in
private theorem four_code {t a b c : M.Domain}
    (tt : M.mem t R) (ar : M.mem a R) (br : M.mem b R) (cr : M.mem c R) :
    ∃ q, M.mem q R ∧ GhNormFourReal (M:=M) w R f g q t a b c := by
  obtain ⟨v,vr,bp⟩ := pair' Z real idx br cr
  obtain ⟨u,ur,ap⟩ := pair' Z real idx ar vr
  obtain ⟨q,qr,tp⟩ := pair' Z real idx tt ur
  exact ⟨q,qr,u,ur,v,vr,tp,ap,bp⟩

include real idx in
private theorem four_inj {q t a b c t' a' b' c' : M.Domain}
    (tt : M.mem t R) (ar : M.mem a R) (br : M.mem b R) (cr : M.mem c R)
    (tt' : M.mem t' R) (ar' : M.mem a' R) (br' : M.mem b' R) (cr' : M.mem c' R)
    (p : GhNormFourReal (M:=M) w R f g q t a b c)
    (p' : GhNormFourReal (M:=M) w R f g q t' a' b' c') : t=t' ∧ a=a' ∧ b=b' ∧ c=c' := by
  have fn {x} (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  obtain ⟨u,ur,v,vr,tu,av,bc⟩ := p
  obtain ⟨u',ur',v',vr',tu',av',bc'⟩ := p'
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fn tt) (fn ur) (fn tt') (fn ur') tu tu'
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fn ar) (fn vr) (fn ar') (fn vr') av av'
  exact ⟨rfl,rfl,gh_codePair_inj Z idx (fn br) (fn cr) (fn br') (fn cr') bc bc'⟩

set_predicate GhNormNameInstruction / ghNormNameInstruction_m (w R f g e X F q y) in M using Z.1,K :=
  ⟪∃ t ∈ R, ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, ∃ i ∈ w, ∃ A ∈ X, ∃ B ∈ X, ∃ C ∈ X,
    GhNormFourReal(w,R,f,g,q,t,a,b,c) ∧ rd_entry0_sat_l(e,i,t) ∧ rd_entry0_sat_l(a,A,F) ∧
      rd_entry0_sat_l(b,B,F) ∧ rd_entry0_sat_l(c,C,F) ∧ GhPick(i,A,B,C,y)⟫

private theorem instruction_delta {n} (w R f g e X F q y : Term n) :
    (ghNormNameInstruction_m w R f g e X F q y).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .conj (four_delta ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) (pick_delta ..)

include real idx in
private theorem instruction_one {q y z : M.Domain} (names : GhNormPartialNames (M:=M) R X F)
    (left : GhNormNameInstruction (M:=M) w R f g e X F q y)
    (right : GhNormNameInstruction (M:=M) w R f g e X F q z) : y=z := by
  obtain ⟨t,tr,a,ar,b,br,c,cr,i,_,A,ax,B,bx,C,cx,four,ti,aA,bB,cC,op⟩ := left
  obtain ⟨s,sr,d,dr,h,hr,j,jr,l,_,A',ax',B',bx',C',cx',four',sl,dA,hB,jC,op'⟩ := right
  obtain ⟨rfl,rfl,rfl,rfl⟩ := four_inj Z real idx tr ar br cr sr dr hr jr four four'
  obtain rfl := ((real.2 t).mp tr).1.2 e i l ti sl
  obtain rfl := names.unique Z ar ax ax' aA dA
  obtain rfl := names.unique Z br bx bx' bB hB
  obtain rfl := names.unique Z cr cx cx' cC jC
  exact gh_pick_unique Z op op'

include real idx in
theorem gh_norm_successor_step_cover (tv : M.TransitiveSet V) (level : Jh_step_d V U)
    (ru : M.mem R U) (xx : M.mem X U) (tx : M.TransitiveSet X) (step : Rd_step_d X Y)
    (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R X F) :
    M.mem Y U ∧ ∃ G, M.mem G U ∧ GhNormPartialNames (M:=M) R Y G := by
  let k := ZF.models_kpi_l Z
  have rud := (jh_step_spec_l k level).1
  have tr := jh_step_transitive_l k tv level
  have yu := rd_step_closed_l K rud xx tx step
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨e,ez,ew⟩ := real.1.1.1
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ ghNormNameInstruction_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest
    delta0 := deltaₛ instruction_delta .. }
  let ρ : Env M 7 := ⟨fun i=>[w,R,f,g,e,X,F].get i,fun _=>w⟩
  obtain ⟨G,gu,law⟩ := gh_norm_successor_binary Z tv level ru yu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
      (Fin.cases (tr w wu e ew) (Fin.cases xx (Fin.cases fu (fun i=>i.elim0))))))))
  have read {q y} (qr : M.mem q R) (yy : M.mem y Y) : Rd_entry_d q y G ↔
      GhNormNameInstruction (M:=M) w R f g e X F q y := by
    rw [law q y qr yy];simp only [φ,schema_eval]
    apply ghNormNameInstruction_sat_l <;> first | exact Z | exact K | exact Z.1
  refine ⟨yu,G,gu,?_,fun q qr y yy z zy qy qz => (gh_norm_obj_eq Z).mpr
    (instruction_one Z real idx names ((read qr yy).mp qy) ((read qr zy).mp qz))⟩
  intro y yy
  have make (i A B C) (iw : M.mem i w) (ax : M.mem A X) (bx : M.mem B X) (cx : M.mem C X)
      (pick : GhPick (M:=M) i A B C y) : ∃ q, M.mem q R ∧ Rd_entry_d q y G := by
    obtain ⟨a,ar,aA⟩ := names.1 A ax
    obtain ⟨b,br,bB⟩ := names.1 B bx
    obtain ⟨c,cr,cC⟩ := names.1 C cx
    obtain ⟨t,tf,law⟩ := fn0_constant_l K (A:=w) iw
    have tt := (real.2 t).mpr (fn0_function_l K tf)
    obtain ⟨q,qr,four⟩ := four_code Z real idx tt ar br cr
    exact ⟨q,qr,(read qr yy).mpr
      ⟨t,tt,a,ar,b,br,c,cr,i,iw,A,ax,B,bx,C,cx,four,(law e i).mpr ⟨ew,rfl⟩,aA,bB,cC,pick⟩⟩
  rcases (step y).mp yy with yx | ⟨op,A,B,C,ax,bx,cx,go⟩
  · exact make e y y y ew yx yx yx (gh_pick_zero Z ez y y y)
  obtain ⟨i,num⟩ := num_exists_l K (pc_tag_l op)
  exact make i A B C (num_mem_l Z.1 real.1 num) ax bx cx (gh_pick_iff.mpr (.inl ⟨op,num,go⟩))

#print axioms gh_norm_successor_step_cover
end UltimateL.Intro.RankMarker
