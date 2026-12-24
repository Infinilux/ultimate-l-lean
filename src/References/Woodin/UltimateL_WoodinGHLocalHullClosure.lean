import UltimateL_WoodinGHLocalSkolemFamily

/-! The range of one concrete model-indexed chart run is closed under
the finite formula family. Pairing allows every padded finite argument
tuple, and one real attempt suffices for any true witness query. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhHullStage / ghHullStage_m (R Q i y) in M :=
  ⟪∃ G, ∃ r ∈ R, rd_entry0_sat_l(i,G,Q) ∧ rd_entry0_sat_l(r,y,G)⟫

include Z in
private theorem hull_tuple_mem {H : M.Domain}
    (pair : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H)
    {n : Nat} (v : Fin (n+1) → M.Domain) (inside : ∀ i, M.mem (v i) H) :
    ∃ t, M.mem t H ∧ Rt_tuple_d v t := by
  induction n with
  | zero => exact ⟨v 0,inside 0,rfl⟩
  | succ n ih =>
    obtain ⟨t,th,h⟩ := ih (fun i => v i.succ) (fun i => inside i.succ)
    obtain ⟨p,pp⟩ := J.total (v 0) t
    exact ⟨p,pair p (v 0) t (inside 0) th pp,t,pp,h⟩

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_local_hull_queries_of_run {w z R C S Q V H T o B : M.Domain}
    (hw : M.IsOmega w) (sc : M.mem S C) (sH : M.mem S H) (sub : M.MemberSubset H C)
    (qf : M.IsSetFunctionFromTo J Q w V)
    (hit : ∀ y, M.mem y H ↔ ∃ i, M.mem i w ∧ ∃ G, Rd_entry_d i G Q ∧
      ∃ r, M.mem r R ∧ Rd_entry_d r y G)
    {Φ : Lr_family} (stock : GhSkolemStock (R := R) Z ⟨⟨S,sc⟩⟩ w z o B T Φ)
    (keep : ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G Q → Rd_entry_d j G' Q →
      ∀ r y, M.mem r R → Rd_entry_d r y G → ∃ r', M.mem r' R ∧ Rd_entry_d r' y G')
    (pair : ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G Q → Rd_entry_d j G' Q →
      ∀ r s a b p, M.mem r R → M.mem s R → Rd_entry_d r a G → Rd_entry_d s b G →
        KPair_d M p a b → ∃ t, M.mem t R ∧ Rd_entry_d t p G')
    (app : ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G Q → Rd_entry_d j G' Q →
      ∀ k L r s t a y, Rd_entry_d k L T → M.mem r R → M.mem s R → Rd_entry_d r t G →
        KPair_d M a t s → Rd_entry_d a y L → ∃ u, M.mem u R ∧ Rd_entry_d u y G') :
    GhHullQueries sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sc⟩⟩ Φ := by
  have adj {i j y} (jw : M.mem j w) (succ : M.SuccessorOf j i) (h : GhHullStage R Q i y) :
      GhHullStage R Q j y := by
    obtain ⟨G,r,rr,ig,ry⟩ := h
    obtain ⟨G',_,jg⟩ := qf.2.2 j jw
    obtain ⟨s,sr,sy⟩ := keep i j G G' succ ig jg r y rr ry
    exact ⟨G',s,sr,jg,sy⟩
  have persist : ∀ j, M.mem j w → ∀ i, M.mem i j →
      ∀ y, GhHullStage R Q i y → GhHullStage R Q j y := by
    apply hw.induction (fun j => ∀ i, M.mem i j → ∀ y, GhHullStage R Q i y → GhHullStage R Q j y)
    · obtainₛ D,read := ⟪j ∈ w | ∀ i ∈ j, ∀ y, GhHullStage(R,Q,i,y) → GhHullStage(R,Q,j,y)⟫
      exact ⟨D,read⟩
    · intro a empty i hi
      exact (empty i hi).elim
    · intro j jw ih k succ i ki y iy
      obtain ⟨k',s',kw'⟩ := hw.1.2 j jw
      have kw : M.mem k w :=
        (Z.1.eq_of_same_members k' k (fun t => (s' t).trans (succ t).symm)) ▸ kw'
      rcases (succ i).mp ki with lt|eq
      · exact adj kw succ (ih i lt y iy)
      · exact adj kw succ ((Z.1.eq_of_same_members i j eq) ▸ iy)
  have both {i j a b} (iw : M.mem i w) (jw : M.mem j w)
      (ia : GhHullStage R Q i a) (jb : GhHullStage R Q j b) :
      ∃ k, M.mem k w ∧ GhHullStage R Q k a ∧ GhHullStage R Q k b := by
    let ord := hw.isOrdinal K
    rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem jw) with rfl|lt|gt
    · exact ⟨i,iw,ia,jb⟩
    · exact ⟨j,jw,persist j jw i lt a ia,jb⟩
    · exact ⟨i,iw,ia,persist i iw j gt b jb⟩
  have pairH p a b (ah : M.mem a H) (bh : M.mem b H) (pp : KPair_d M p a b) : M.mem p H := by
    obtain ⟨i,iw,G,ig,r,rr,ra⟩ := (hit a).mp ah
    obtain ⟨j,jw,L,jl,s,sr,sb⟩ := (hit b).mp bh
    obtain ⟨k,kw,⟨P,x,xr,kp,xa⟩,⟨P',y,yr,kp',yb⟩⟩ :=
      both iw jw ⟨G,r,rr,ig,ra⟩ ⟨L,s,sr,jl,sb⟩
    have eq := qf.1.2 k P P' kp kp'
    subst P'
    obtain ⟨l,next,lw⟩ := hw.1.2 k kw
    obtain ⟨D,_,ld⟩ := qf.2.2 l lw
    obtain ⟨u,ur,up⟩ := pair k l P D next kp ld x y a b p xr yr xa yb pp
    exact (hit p).mpr ⟨l,lw,D,ld,u,ur,up⟩
  intro q member ρ witness
  let η := image_env_l (ghHullInc sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sc⟩⟩) ρ
  let v : Fin (q.1+1) → {y // M.mem y C} := Fin.lastCases ⟨S,sc⟩ η.bound
  have eq j : v j.castSucc = η.bound j := Fin.lastCases_castSucc ..
  have vlast : v (Fin.last q.1) = ⟨S,sc⟩ := Fin.lastCases_last ..
  have vh : ∀ j, M.mem (v j).val H := by
    apply Fin.lastCases
    · rw [vlast]
      exact sH
    · intro j
      rw [eq j]
      exact (ρ.bound j).property
  obtain ⟨t,th,tp⟩ := hull_tuple_mem Z pairH (fun i => (v i).val) vh
  obtain ⟨k,L,kl,resp⟩ := stock.2.2 q member
  obtain ⟨r,a,y,rr,pa,ay,truth⟩ := resp η v t (sub t th) eq tp witness
  obtain ⟨i,iw,G,ig,s,sr,st⟩ := (hit t).mp th
  obtain ⟨j,next,jw⟩ := hw.1.2 i iw
  obtain ⟨G',_,jg⟩ := qf.2.2 j jw
  obtain ⟨u,ur,uy⟩ := app i j G G' next ig jg k L s r t a y.val kl sr rr st pa ay
  have yh := (hit y.val).mpr ⟨j,jw,G',jg,u,ur,uy⟩
  exact ⟨⟨y.val,yh⟩,truth⟩

#print axioms gh_local_hull_queries_of_run
end UltimateL.Intro.RankMarker
