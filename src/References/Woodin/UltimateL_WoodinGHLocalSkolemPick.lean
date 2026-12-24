import UltimateL_WoodinGHLocalFiniteHull
import UltimateL_WoodinGHMartinSourceLex

/-! A Skolem attempt in a local Jensen stage minimizes the ordinal tape,
not a real. The real input can run through every real name at that tape.
The resulting total operation takes an actual tuple of arguments and one
real attempt; failure denotes a fixed real-named point. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhBoundedNameVal / ghBoundedNameVal_m (PR D p r z) in M :=
  ⟪∃ a ∈ PR, kpair0_sat_l(a,p,r) ∧ rd_entry0_sat_l(a,z,D)⟫

theorem ghBoundedNameVal_delta {n} (PR D p r z : Term n) :
    (ghBoundedNameVal_m PR D p r z).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

private set_predicate GhLocalNameHit / ghLocalNameHit_m (R C PR D W t p) in M :=
  ⟪∃ r ∈ R, ∃ y ∈ C, GhBoundedNameVal(PR,D,p,r,y) ∧ rd_entry0_sat_l(y,t,W)⟫

private theorem localNameHit_delta {n} (R C PR D W t p : Term n) :
    (ghLocalNameHit_m R C PR D W t p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ghBoundedNameVal_delta ..) (rd_entry0_delta_l ..)))

private set_predicate GhLocalNameLeast / ghLocalNameLeast_m (R C P PR D O W t p) in M :=
  ⟪GhLocalNameHit(R,C,PR,D,W,t,p) ∧
    ∀ q ∈ P, rd_entry0_sat_l(q,p,O) → ¬ GhLocalNameHit(R,C,PR,D,W,t,q)⟫

private theorem localNameLeast_delta {n} (R C P PR D O W t p : Term n) :
    (ghLocalNameLeast_m R C P PR D O W t p).IsDelta0 :=
  .conj (localNameHit_delta ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (localNameHit_delta ..))))

private set_predicate GhLocalNamePick / ghLocalNamePick_m (R C P PR D O W t r y) in M :=
  ⟪∃ p ∈ P, GhLocalNameLeast(R,C,P,PR,D,O,W,t,p) ∧
    GhBoundedNameVal(PR,D,p,r,y) ∧ rd_entry0_sat_l(y,t,W)⟫

private theorem localNamePick_delta {n} (R C P PR D O W t r y : Term n) :
    (ghLocalNamePick_m R C P PR D O W t r y).IsDelta0 :=
  .existsMem _ (.conj (localNameLeast_delta ..) (.conj (ghBoundedNameVal_delta ..) (rd_entry0_delta_l ..)))

private set_predicate GhLocalSkolemRow / ghLocalSkolemRow_m (R C P PR D O W u B h) in M using Z.1 :=
  ⟪∃ t ∈ C, ∃ r ∈ R, ∃ y ∈ C, ∃ a ∈ B, kpair0_sat_l(a,t,r) ∧ kpair0_sat_l(h,a,y) ∧
    (GhLocalNamePick(R,C,P,PR,D,O,W,t,r,y) ∨
      ((¬ ∃ z ∈ C, GhLocalNamePick(R,C,P,PR,D,O,W,t,r,z)) ∧
        Formula.satisfies_extensionalEq_iff_eq(y,u)))⟫

private theorem localSkolemRow_delta {n} (R C P PR D O W u B h : Term n) :
    (ghLocalSkolemRow_m R C P PR D O W u B h).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_)))
  exact .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.disj (localNamePick_delta ..)
    (.conj (.neg (.existsMem _ (localNamePick_delta ..))) (.atom _ _ _))))

variable {R C P PR D O W u B X S β : M.Domain}

include Z in
private theorem localNameLeast_exists (order : M.IsSetCodedWellOrder J O P) {t : M.Domain}
    (hit : ∃ p, M.mem p P ∧ GhLocalNameHit (M := M) R C PR D W t p) :
    ∃ p, M.mem p P ∧ GhLocalNameLeast (M := M) R C P PR D O W t p := by
  obtainₛ A,read := ⟪p ∈ P | GhLocalNameHit(R,C,PR,D,W,t,p)⟫
  have sub : M.MemberSubset A P := fun p pa => ((read p).mp pa).1
  obtain ⟨p,pa,least⟩ := order.2 A sub (hit.imp fun a h => (read a).mpr h)
  refine ⟨p,sub p pa,((read p).mp pa).2,?_⟩
  intro q qp lt hq
  rcases least q ((read q).mpr ⟨qp,hq⟩) with same|gt
  · have eq := Z.1.eq_of_same_members p q same
    exact order.1.2.1.1 p (sub p pa) (eq.symm ▸ lt)
  · exact order.1.2.1.1 q qp (order.1.2.1.2 q qp p (sub p pa) q qp lt gt)

include Z in
private theorem localNameLeast_unique (order : M.IsSetCodedWellOrder J O P)
    {t p q : M.Domain} (pp : M.mem p P) (qp : M.mem q P)
    (pl : GhLocalNameLeast (M := M) R C P PR D O W t p)
    (ql : GhLocalNameLeast (M := M) R C P PR D O W t q) : p = q := by
  rcases order.1.2.2 p pp q qp with same|lt|gt
  · exact Z.1.eq_of_same_members p q same
  · exact (ql.2 p pp lt pl.1).elim
  · exact (pl.2 q qp gt ql.1).elim

include Z in
set_option maxHeartbeats 1900000 in
/-- Build one actual total Skolem graph in the high X. Truth of a fixed
query is read from W, and the potential value is selected by the real
attempt, never by well-ordering the reals. -/
theorem gh_local_skolem_apply
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (rX : M.mem R X) (cX : M.mem C X) (pX : M.mem P X) (prX : M.mem PR X)
    (dX : M.mem D X) (oX : M.mem O X) (wX : M.mem W X) (uc : M.mem u C)
    (order : M.IsSetCodedWellOrder J O P)
    (single : ∀ p r y z, GhBoundedNameVal (M := M) PR D p r y →
      GhBoundedNameVal (M := M) PR D p r z → y = z)
    (covers : ∀ y, M.mem y C → ∃ p r, M.mem p P ∧ M.mem r R ∧ GhBoundedNameVal (M := M) PR D p r y)
    (bX : M.mem B X) (pairs : M.IsCartesianProduct J B C R) :
    ∃ G, M.mem G X ∧ M.IsSetFunctionFromTo J G B C ∧
      ∀ t y, M.mem t C → M.mem y C → Rd_entry_d y t W →
        ∃ r a z, M.mem r R ∧ KPair_d M a t r ∧ M.mem z C ∧
          Rd_entry_d a z G ∧ Rd_entry_d z t W := by
  have tx := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨BC,bcX,bc⟩ := gh_club_product Z rud bX cX
  let φ : Delta0UnarySchema 9 := {
    code := closedₛ ghLocalSkolemRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest
    delta0 := deltaₛ localSkolemRow_delta .. }
  let ρ : Env M 9 := ⟨fun i => [R,C,P,PR,D,O,W,u,B].get i,fun _ => R⟩
  obtain ⟨G,gX,filter⟩ := plain_jensen_limit_separation Z lim trS up bcX φ ρ
    (Fin.cases rX (Fin.cases cX (Fin.cases pX (Fin.cases prX (Fin.cases dX (Fin.cases oX
      (Fin.cases wX (Fin.cases (tx C cX u uc) (Fin.cases bX (fun i => i.elim0))))))))))
  have law h : M.mem h G ↔ M.mem h BC ∧ GhLocalSkolemRow (M := M) R C P PR D O W u B h := by
    rw [filter]; simp only [φ,schema_read,ghLocalSkolemRow_sat_l Z]; rfl
  let Pick := GhLocalNamePick (M := M) R C P PR D O W
  let Out t r y := Pick t r y ∨ ((¬ ∃ z, M.mem z C ∧ Pick t r z) ∧ y = u)
  have graph {a t r y} (pair : KPair_d M a t r) :
      Rd_entry_d a y G ↔ M.mem t C ∧ M.mem r R ∧ M.mem y C ∧ Out t r y := by
    constructor
    · rintro ⟨h,ah,hg⟩
      obtain ⟨_,t',tc,r',rr,y',yc,a',_,pair',ah',out⟩ := (law h).mp hg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ah ah'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨tc,rr,yc,out⟩
    · rintro ⟨tc,rr,yc,out⟩
      have ab := (pairs a).mpr ⟨t,tc,r,rr,pair⟩
      obtain ⟨h,ah⟩ := J.total a y
      exact ⟨h,ah,(law h).mpr ⟨(bc h).mpr ⟨a,ab,y,yc,ah⟩,t,tc,r,rr,y,yc,a,ab,pair,ah,out⟩⟩
  have one t r y z (hy : Pick t r y) (hz : Pick t r z) : y = z := by
    obtain ⟨p,pp,min,ny,_⟩ := hy
    obtain ⟨q,qp,min',nz,_⟩ := hz
    obtain rfl := localNameLeast_unique Z order pp qp min min'
    exact single p r y z ny nz
  have total a (ab : M.mem a B) : ∃ y, M.mem y C ∧ Rd_entry_d a y G := by
    obtain ⟨t,tc,r,rr,pair⟩ := (pairs a).mp ab
    by_cases h : ∃ z, M.mem z C ∧ Pick t r z
    · obtain ⟨z,zc,hz⟩ := h
      exact ⟨z,zc,(graph pair).mpr ⟨tc,rr,zc,.inl hz⟩⟩
    · exact ⟨u,uc,(graph pair).mpr ⟨tc,rr,uc,.inr ⟨h,rfl⟩⟩⟩
  have bound a y (ay : Rd_entry_d a y G) : M.mem a B ∧ M.mem y C := by
    obtain ⟨h,p,hg⟩ := ay
    obtain ⟨q,qb,z,zc,pp⟩ := (bc h).mp ((law h).mp hg).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p pp
    exact ⟨qb,zc⟩
  refine ⟨G,gX,⟨⟨?_,?_⟩,?_,total⟩,?_⟩
  · intro h hg
    obtain ⟨a,_,y,_,pair⟩ := (bc h).mp ((law h).mp hg).1
    exact ⟨a,y,pair⟩
  · intro a y z ay az
    obtain ⟨t,_,r,_,pair⟩ := (pairs a).mp (bound a y ay).1
    obtain ⟨_,_,yc,hy⟩ := (graph pair).mp ay
    obtain ⟨_,_,zc,hz⟩ := (graph pair).mp az
    rcases hy with hy|hy <;> rcases hz with hz|hz
    · exact one t r y z hy hz
    · exact (hz.1 ⟨y,yc,hy⟩).elim
    · exact (hy.1 ⟨z,zc,hz⟩).elim
    · exact hy.2.trans hz.2.symm
  · exact fun a => ⟨fun ab => (total a ab).imp fun _ hy => hy.2,
      fun ⟨y,ay⟩ => (bound a y ay).1⟩
  · intro t y tc yc yt
    obtain ⟨p,r,pp,rr,val⟩ := covers y yc
    obtain ⟨m,mp,min⟩ := localNameLeast_exists Z order ⟨p,pp,r,rr,y,yc,val,yt⟩
    obtain ⟨s,sr,z,zc,mz,zt⟩ := min.1
    obtain ⟨a,ta⟩ := J.total t s
    exact ⟨s,a,z,sr,ta,zc,(graph ta).mpr ⟨tc,sr,zc,.inl ⟨m,mp,min,mz,zt⟩⟩,zt⟩

include Z in
set_option maxHeartbeats 1700000 in
/-- Actual tuple coding of each native query. Append one dummy to the
assignment, so the same positive-arity tuple convention includes the
parameter-free case. -/
theorem gh_local_query_truth_table {n} (q : UnarySchema n)
    (rud : Rd_closed_d X) (cX : M.mem C X) (tc : M.TransitiveSet C)
    (cn : Nonempty {x // M.mem x C}) :
    ∃ W, M.mem W X ∧ ∀ (ρ : Env (rt_model_l C cn) n)
      (v : Fin (n+1) → (rt_model_l C cn).Domain) t (y : (rt_model_l C cn).Domain),
      (∀ i, v i.castSucc = ρ.bound i) → Rt_tuple_d (fun i => (v i).val) t →
      (Rd_entry_d y.val t W ↔ q.denote ρ y) := by
  obtain ⟨W,wX,h⟩ := rt_formula_l K rud cX tc cn (n := n+1) q.code.erase q.code.closed Fin.castSucc
  refine ⟨W,wX,?_⟩
  intro ρ v t y vs tuple
  let a : Rt_env C (n+1) := Fin.cases y v
  have ht : Formula.satisfies (rt_env_l cn Fin.castSucc a) q.code.erase ↔ q.denote ρ y := by
    apply (Formula.closed_env_l _ q.code.closed (ρ := rt_env_l cn Fin.castSucc a) (η := ρ.push y) ?_).trans
      (UnarySchema.denote_iff q ρ y).symm
    exact funext (Fin.cases rfl fun i => vs i)
  constructor
  · rintro ⟨p,py,pw⟩
    obtain ⟨d,hd,ok⟩ := (h p).mp pw
    have eq := rt_env_inj_l hd (show Rt_tuple_d (fun i => (a i).val) p from ⟨t,py,tuple⟩)
    exact ht.mp (eq ▸ ok)
  · intro hit
    obtain ⟨p,py⟩ := J.total y.val t
    exact ⟨p,py,(h p).mpr ⟨a,⟨t,py,tuple⟩,ht.mpr hit⟩⟩

#print axioms gh_local_skolem_apply
#print axioms gh_local_query_truth_table
end UltimateL.Intro.RankMarker
