import UltimateL_WoodinGHLocalOmegaReplay

/-! The actual internally indexed run of a deterministic bounded operation
belongs to the Jensen carrier once its individual values have a uniform
Jensen support. Every value of the graph is recovered from a finite prefix
with a local verification and the same zero and successor clauses. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {d : Nat} (op : Delta0BinarySchema d)

private set_predicate GhExactReplay / ghExactReplay_m (v:assign[d] B a z n H) in M using op :=
  ⟪Fn0_d(n,B,H) ∧ rd_entry0_sat_l(z,a,H) ∧
    ∀ i ∈ n, ∀ j ∈ n, KP.succ0_sat_l(j,i) → ∀ x ∈ B, ∀ y ∈ B,
      rd_entry0_sat_l(i,x,H) → rd_entry0_sat_l(j,y,H) →
        binary_pred_anchor_l[(op.toBinarySchema)] (v,x,y,a)⟫

private theorem exactReplay_delta {n} (v : Fin d → Term n) (B a z n' H : Term n) :
    (ghExactReplay_m op v B a z n' H).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.conj (rd_entry0_delta_l ..) ?_)
  exact .forallMem _ <| .forallMem _ <| .imp (KP.succ0_delta_l ..) <| .forallMem _ <| .forallMem _ <|
    .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (op.delta0.bind_l _)

private set_predicate GhReplayRow / ghReplayRow_m (v:assign[d] w B L a z h) in M using op :=
  ⟪∃ i ∈ w, ∃ y ∈ B, kpair0_sat_l(h,i,y) ∧
    ∃ n ∈ w, i ∈ n ∧ ∃ H ∈ L, GhExactReplay(v,B,a,z,n,H) ∧ rd_entry0_sat_l(i,y,H)⟫

private theorem replayRow_delta {n} (v : Fin d → Term n) (w B L a z h : Term n) :
    (ghReplayRow_m op v w B L a z h).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ ?_)))
  exact .conj (.mem _ _) (.existsMem _ (.conj (exactReplay_delta op ..) (rd_entry0_delta_l ..)))

variable {w S X β Q V B a z : M.Domain} (v : Fin d → M.Domain)

include Z in
set_option maxHeartbeats 1450000 in
private theorem localReplay_sound (hw : M.IsOmega w) (hz : ∀ x, ¬ M.mem x z)
    (fn : M.IsSetFunctionFromTo J Q w V) (zero : Rd_entry_d z a Q)
    (steps : ∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x Q → Rd_entry_d j y Q →
      op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y)
    (single : ∀ x, M.mem x V → ∀ y y', op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y →
      op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y' → y = y')
    {n H : M.Domain} (nw : M.mem n w)
    (h : GhExactReplay (M := M) op ⟨v,fun _ => a⟩ B a z n H) :
    ∀ i, M.mem i w → ∀ y, Rd_entry_d i y H → Rd_entry_d i y Q := by
  have ord := hw.isOrdinal K
  have all : ∀ i, M.mem i w → ∀ y, Rd_entry_d i y H → Rd_entry_d i y Q := by
    apply hw.induction (fun i => ∀ y, Rd_entry_d i y H → Rd_entry_d i y Q)
    · obtainₛ E,read := ⟪i ∈ w | ∀ y, rd_entry0_sat_l(i,y,H) → rd_entry0_sat_l(i,y,Q)⟫
      exact ⟨E,read⟩
    · intro e he y ey
      have eq : e = z := Z.1.eq_of_same_members e z (fun x => iff_of_false (he x) (hz x))
      subst e
      have eq := (fn0_function_l K h.1).1.2 z y a ey h.2.1
      exact eq.symm ▸ zero
    · intro i iw ih j ji y jy
      have jn := (h.1.bound_l jy).1
      have yn := (h.1.bound_l jy).2
      have in' := (ord.mem nw).transitive j jn i ji.predecessor_mem
      obtain ⟨x,xb,ix⟩ := h.1.2.1 i in'
      have jω : M.mem j w := ord.transitive n nw j jn
      obtain ⟨y',_,jy'⟩ := fn.2.2 j jω
      have haveX := ih x ix
      have xV := fn.output_mem_of_pairMember haveX
      have ylaw := h.2.2 i in' j jn ji x xb y yn ix jy
      have y'law := steps i j x y' ji haveX jy'
      exact (single x xV y y' ylaw y'law).symm ▸ jy'
  exact all

include Z in
set_option maxHeartbeats 2000000 in
/-- Capture the same genuine omega graph Q in the limit X, not an
extension or a different choice of charts. The operation is total only
on the actual run; uniqueness is needed at its previous values. -/
theorem gh_local_omega_replay (hw : M.IsOmega w) (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (wX : M.mem w X) (aX : M.mem a X) (hv : ∀ i, M.mem (v i) X)
    (bX : M.mem B X) (inB : ∀ i y, Rd_entry_d i y Q → M.mem y B)
    (fn : M.IsSetFunctionFromTo J Q w V) (zero : Rd_entry_d z a Q)
    (steps : ∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x Q → Rd_entry_d j y Q →
      op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y)
    (single : ∀ x, M.mem x V → ∀ y y', op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y →
      op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y' → y = y') : M.mem Q X := by
  have tx := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  have zX := tx w wX z zw
  obtain ⟨L,lX,words⟩ := gh_local_finite_word_space Z hw lim trS up wX bX
  obtain ⟨P,pX,pairs⟩ := gh_club_product Z rud wX bX
  let ts : Fin d → Term (5+d+1) := fun i => .bound (Fin.natAdd 5 i).succ
  let ps : Fin 5 → Term (5+d+1) := fun i => .bound (Fin.castAdd d i).succ
  let φ : Delta0UnarySchema (5+d) := {
    code := closedₛ[by apply ghReplayRow_m_freeClosed <;> first | intro i; rfl | rfl] ghReplayRow_m op ts (ps 0) (ps 1) (ps 2) (ps 3) (ps 4) .newest
    delta0 := deltaₛ replayRow_delta .. }
  let ρ : Env M (5+d) := ⟨Fin.addCases (fun i => [w,B,L,a,z].get i) v,fun _ => a⟩
  have params : ∀ i, M.mem (ρ.bound i) X := by
    apply Fin.addCases
    · intro i
      have h : M.mem ([w,B,L,a,z].get i) X :=
        Fin.cases wX (Fin.cases bX (Fin.cases lX (Fin.cases aX (Fin.cases zX (fun i => i.elim0))))) i
      simpa only [ρ,Fin.addCases_left] using h
    · intro i
      simpa only [ρ,Fin.addCases_right] using hv i
  obtain ⟨D,dx,filter⟩ := plain_jensen_limit_separation Z lim trS up pX φ ρ params
  have law p : M.mem p D ↔ M.mem p P ∧ GhReplayRow (M := M) op ⟨v,fun _ => a⟩ w B L a z p := by
    rw [filter]
    simp only [φ,schema_read,ghReplayRow_sat_l op Z.1]
    have h : (fun i => (ts i).eval (ρ.push p)) = v := by
      funext i
      change ρ.bound (Fin.natAdd 5 i) = v i
      simp only [ρ,Fin.addCases_right]
    have arg (i : Fin 5) : (ps i).eval (ρ.push p) = [w,B,L,a,z].get i := by
      change ρ.bound (Fin.castAdd d i) = _
      simp only [ρ,Fin.addCases_left]
    rw [h,arg 0,arg 1,arg 2,arg 3,arg 4]
    rfl
  have ord := hw.isOrdinal K
  suffices eq : D = Q by exact eq ▸ dx
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pd
    obtain ⟨_,i,iw,y,yb,py,n,nw,_,H,_,run,iy⟩ := (law p).mp pd
    obtain ⟨h,hy,hq⟩ := localReplay_sound Z op v hw hz fn zero steps single nw run i iw y iy
    exact kpair_unique_l M Z.1 hy py ▸ hq
  · intro pq
    obtain ⟨i,y,py⟩ := fn.1.1 p pq
    have iy : Rd_entry_d i y Q := ⟨p,py,pq⟩
    have iw := fn.input_mem_of_pairMember iy
    have yb := inB i y iy
    obtain ⟨n,nc,nw⟩ := hw.1.2 i iw
    have zn : M.mem z n := by
      rcases KP.ordinal_trichotomy_l K (ord.mem zw) (ord.mem iw) with eq|lt|gt
      · exact eq.symm ▸ nc.predecessor_mem
      · exact (ord.mem nw).transitive i nc.predecessor_mem z lt
      · exact (hz i gt).elim
    obtainₛ Q',read := ⟪Q ↾ n⟫ using J
    have q'f : M.IsSetFunctionFromTo J Q' n B := by
      refine ⟨⟨read.1,?_⟩,?_,?_⟩
      · intro j p q jp jq
        exact fn.1.2 j p q ((read.2 j p).mp jp).2 ((read.2 j q).mp jq).2
      · intro j
        refine ⟨?_,fun ⟨y,jy⟩ => ((read.2 j y).mp jy).1⟩
        intro jn
        obtain ⟨y,_,jy⟩ := fn.2.2 j (ord.transitive n nw j jn)
        exact ⟨y,(read.2 j y).mpr ⟨jn,jy⟩⟩
      · intro j jn
        obtain ⟨y,_,jy⟩ := fn.2.2 j (ord.transitive n nw j jn)
        exact ⟨y,inB j y jy,(read.2 j y).mpr ⟨jn,jy⟩⟩
    have run : GhExactReplay (M := M) op ⟨v,fun _ => a⟩ B a z n Q' := ⟨fn0_of_function_l K q'f,
      (read.2 z a).mpr ⟨zn,zero⟩,fun j _ k _ kj x _ y _ jx ky =>
        steps j k x y kj ((read.2 j x).mp jx).2 ((read.2 k y).mp ky).2⟩
    exact (law p).mpr ⟨(pairs p).mpr ⟨i,iw,y,yb,py⟩,i,iw,y,yb,py,n,nw,nc.predecessor_mem,
      Q',(words Q').mpr ⟨n,nw,q'f⟩,run,(read.2 i y).mpr ⟨nc.predecessor_mem,iy⟩⟩

include Z in
/-- Cofinality supplies the uniform support required by the exact
bounded replay. -/
theorem gh_local_omega_replay_of_no_cofinal (hw : M.IsOmega w) (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (wX : M.mem w X) (aX : M.mem a X) (hv : ∀ i, M.mem (v i) X)
    (cf : ¬ M.IsCofinality J w β) (inX : ∀ i y, Rd_entry_d i y Q → M.mem y X)
    (fn : M.IsSetFunctionFromTo J Q w V) (zero : Rd_entry_d z a Q)
    (steps : ∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x Q → Rd_entry_d j y Q →
      op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y)
    (single : ∀ x, M.mem x V → ∀ y y', op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y →
      op.toBinarySchema.denote ⟨v,fun _ => a⟩ x y' → y = y') : M.mem Q X := by
  obtain ⟨b,B,_,_,bX,inc⟩ := gh_local_omega_jensen_support Z hw lim up cf fn inX
  exact gh_local_omega_replay Z op v hw hz zw lim trS up wX aX hv bX inc fn zero steps single

#print axioms gh_local_omega_replay
#print axioms gh_local_omega_replay_of_no_cofinal
end UltimateL.Intro.RankMarker
