import UltimateL_WoodinGHLarsonConcreteCheck

/-! Transfer a generic filter through the genuine local/global induced
subcode isomorphism, without changing its real name. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_filter_pullback_of_slice
    {w A Y f P Q B τ P' Q' B' τ' G x : M.Domain}
    (fFn : Fn0_d A Y f) (onto : M.IsSetSurjectiveOnto J f A Y)
    (sub : M.MemberSubset P' A)
    (cond : ∀ p a, Rd_entry_d p a f → (M.mem p P' ↔ M.mem a P))
    (order : ∀ p q a b, Rd_entry_d p a f → Rd_entry_d q b f →
      (Rd_entry_d p q Q' ↔ Rd_entry_d a b Q))
    (rows : ∀ k a D', Rd_entry_d k a f → Rd_entry_d k D' B' →
      ∃ D, Rd_entry_d a D B ∧ ∀ p b, Rd_entry_d p b f → (M.mem p D' ↔ M.mem b D))
    (digit : ∀ p a i m, Rd_entry_d p a f →
      (GhLarsonNamePair τ' p i m ↔ GhLarsonNamePair τ a i m))
    (g : GhLarsonFilterOn P Q B Y G) (vx : GhLarsonValueOn w τ G x) :
    ∃ G', GhLarsonFilterOn P' Q' B' A G' ∧ GhLarsonValueOn w τ' G' x := by
  obtainₛ G',gg := ⟪p ∈ A | ∃ a ∈ G, rd_entry0_sat_l(p,a,f)⟫ using J
  have get {p a} (pa : Rd_entry_d p a f) :
      M.mem p G' ↔ M.mem a G := by
    refine ⟨?_,fun ag => (gg p).mpr ⟨(fFn.bound_l pa).1,a,ag,pa⟩⟩
    rintro pg
    obtain ⟨_,b,bg,pb⟩ := (gg p).mp pg
    exact (fn0_function_l K fFn).1.2 p b a pb pa ▸ bg
  have liftG {a} (ag : M.mem a G) : ∃ p, M.mem p G' ∧ Rd_entry_d p a f := by
    obtain ⟨p,_,pa⟩ := onto a (g.2.1 a ag)
    exact ⟨p,(get pa).mpr ag,pa⟩
  have gp {p} (pg : M.mem p G') : M.mem p P' := by
    obtain ⟨_,a,ag,pa⟩ := (gg p).mp pg
    exact (cond p a pa).mpr (g.1 a ag)
  refine ⟨G',⟨fun p => gp,fun p pg => ((gg p).mp pg).1,?_,?_,?_,?_⟩,?_⟩
  · obtain ⟨a,ag⟩ := g.2.2.1
    obtain ⟨p,pg,_⟩ := liftG ag
    exact ⟨p,pg⟩
  · intro p pg q qp _ pq
    obtain ⟨_,a,ag,pa⟩ := (gg p).mp pg
    obtain ⟨b,by',qb⟩ := fFn.2.1 q (sub q qp)
    exact (get qb).mpr (g.2.2.2.1 a ag b ((cond q b qb).mp qp) by'
      ((order p q a b pa qb).mp pq))
  · intro p pg q qg
    obtain ⟨_,a,ag,pa⟩ := (gg p).mp pg
    obtain ⟨_,b,bg,qb⟩ := (gg q).mp qg
    obtain ⟨c,cg,ca,cb⟩ := g.2.2.2.2.1 a ag b bg
    obtain ⟨r,rg,rc⟩ := liftG cg
    exact ⟨r,rg,(order r p c a rc pa).mpr ca,(order r q c b rc qb).mpr cb⟩
  · intro k ka D' kd
    obtain ⟨a,ay,ka'⟩ := fFn.2.1 k ka
    obtain ⟨D,d,matchRow⟩ := rows k a D' ka' kd
    obtain ⟨b,bg,bd⟩ := g.2.2.2.2.2 a ay D d
    obtain ⟨p,pg,pb⟩ := liftG bg
    exact ⟨p,pg,(matchRow p b pb).mpr bd⟩
  · intro i m
    refine (vx i m).trans ⟨?_,?_⟩
    · rintro ⟨iw,a,ag,da⟩
      obtain ⟨p,pg,pa⟩ := liftG ag
      exact ⟨iw,p,pg,(digit p a i m pa).mpr da⟩
    · rintro ⟨iw,p,pg,dp⟩
      obtain ⟨_,a,ag,pa⟩ := (gg p).mp pg
      exact ⟨iw,a,ag,(digit p a i m pa).mp dp⟩

#print axioms gh_larson_filter_pullback_of_slice
end UltimateL.Intro.RankMarker
