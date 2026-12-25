import UltimateL_Woodin44ODFrameRead

/-! Case II core: no positive condition can strengthen (u,u). Two
actual local points use the *same* right generic and the *same* name.
The forced negation concerns the actual original Q's two-coordinate formula. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
set_option maxHeartbeats 1400000
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include W Z
theorem gh_cj_bad_forces_negative {p w X I₀ : N.Domain} {hi : Hb_d p I₀}
    (fr : GhCjHodFrame W p w X I₀ hi) (loc : Baire_d I w X) (c : GhCjCodePool W p X I₀)
    (shared : GhCjSharedSupply W e p X I₀) {R Q : M.Domain} (eqv : Qt_equiv_d R Q)
    {φ : Formula 1 4} {ρ : Env (GhCjH W p) 4} (read : GhCjFrameRead W e fr R Q φ ρ)
    {u : (GhCjH W p).Domain} (ui : N.mem u.val I₀)
    (bad : ∀ i, N.mem i I₀ → GhCjStronger W p i u.val → ∀ V, GhCjODMin W p V i →
      ∃ x z, N.mem x V ∧ N.mem z V ∧ ¬Rd_entry_d (e.map x) (e.map z) Q)
    {b : (GhCjH W p).Domain} (bp : KPair_d (GhCjH W p) b u u) :
    Forces_d (GhCjH W p) fr.J₂ fr.S₂ fr.J₂ (.neg φ) ρ b := by
  let H := GhCjH W p
  let K := ghCjWH W p
  let h := ghCjHodMap W p
  let f := h.composed e
  let P : H.Domain := ⟨I₀,hi⟩
  have sameP : fr.carrier=P := Subtype.ext fr.carrier_eq
  have pr : Prod_d K P fr.S P fr.S fr.J₂ fr.S₂ := by rw [← sameP]; exact fr.prod
  have bc := (pr.pair b).mpr ⟨u,ui,u,ui,bp⟩
  apply (forces_neg_l K.1 φ ρ b).mpr
  intro q qb pos
  obtain ⟨k,ki,l,li,ql⟩ := (pr.pair q).mp qb.1
  obtain ⟨ku,_⟩ := (pr.pair_order_l K qb.1 bc ql bp).mp qb.2.2
  have ksu : GhCjStronger W p k.val u.val :=
    ((fr.edge _ _).mp ((image_entry_iff_l h.map h.inj h.full (KP.exists_pair (ZF.modelsKP K)) W.1 k u fr.S).mp ku)).2.2
  obtain ⟨V,cond,cV⟩ := (c k.val).mp ki
  obtain ⟨x,z,xv,zv,notxz⟩ := bad k.val ki ksu V cV
  obtain ⟨H₂,lH,subH,hf,point⟩ := shared l.val li
  let right := fun t : H.Domain => M.mem (e.map t.val) H₂
  have run (a : N.Domain) (av : N.mem a V) :
      ∃ y, GhCjActivated f fr.Y fr.D right y ∧ Rd_entry_d (e.map a) y Q := by
    have ax := cond.2.1 a av
    obtain ⟨F,frd,hits⟩ := point a ax
    have fg := gh_cj_point_filter W (ob_of_od_l W p (gh_baire_od W loc)) ax c frd
    let left := fun t : H.Domain => N.mem t.val F
    have gm : Generic_d H fr.J₂ fr.S₂ fr.J₂ (GhCjPairFilter left right) :=
      gh_cj_hod_pair_is_generic W hi fg hf hits fr.S fr.J₂ fr.S₂ fr.edge pr fr.order
    have gb : GhCjPairFilter left right fr.base := ⟨_,_,fr.basePair,fr.top_in W c fg,fr.top_in W c hf⟩
    have gq : GhCjPairFilter left right q := ⟨k,l,ql,(frd k.val).mpr ⟨ki,V,cV,av⟩,lH⟩
    have subF : M.MemberSubset (e.map F) (e.map I₀) := by
      intro y yf
      obtain ⟨r,rf,rfl⟩ := (e.full F y).mp yf
      exact e.mem.mpr (fg.proper r rf)
    let aF := fun t : H.Domain => M.mem (f.map t) (e.map F)
    have al : aF=left := funext fun t => propext (e.mem (x:=t.val) (a:=F))
    have rt : (fun t : H.Domain => M.mem (f.map t) H₂)=right := rfl
    obtain ⟨x',y,ax',ay,truth⟩ := read (e.map F) H₂ subF subH
      (show Generic_d H fr.J₂ fr.S₂ fr.J₂ (GhCjPairFilter aF right) from al.symm ▸ gm)
      (show GhCjPairFilter aF right fr.base from al.symm ▸ gb)
    have act : GhCjActivated f fr.Y fr.D left x' := by
      change GhCjActivated f fr.Y fr.D aF x' at ax'
      rw [al] at ax'
      exact ax'
    have equal := gh_cj_point_value_up W Z K h e f (fun _ => rfl)
      (I₀:=P) fg.proper (gh_cj_local_point_exact W loc fr.digits c fr.table ax frd) act
    have res := truth.mp ⟨q,(show GhCjPairFilter aF right q from al.symm ▸ gq),pos⟩
    exact ⟨y,ay,equal ▸ res.2.2⟩
  obtain ⟨y,yr,xy⟩ := run x xv
  obtain ⟨y',yr',zy⟩ := run z zv
  have yy : y'=y := Z.1.eq_of_same_members y' y fun t => (yr' t).trans (yr t).symm
  exact notxz (eqv.trans _ _ _ xy (eqv.symm _ _ (yy ▸ zy)))

#print axioms gh_cj_bad_forces_negative
end UltimateL.Intro.RankMarker
