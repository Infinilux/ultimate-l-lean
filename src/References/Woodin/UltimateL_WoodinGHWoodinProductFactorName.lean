import UltimateL_WoodinGHLarsonFibreAtomic
import YesMetaZFC.Model.Forcing.Boolean.NameComplete

/-! # An actual intermediate generic set supplies the complete-homomorphism name

The filter is not supplied as a name or a complete embedding. Its actual
ambient membership and its presence in the large realised extension
determine a name, the full homomorphism data, and the exact filter read
by the checked names of the original ground. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal BooleanZF
open UltimateL.Sealing
variable {M N : Structure.{0}} (W : N.Models ZF)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
variable (e : FullMap N M) {B R z Q S v : N.Domain} {G : N.Domain → Prop} {F : M.Domain}
local_alias "E" => extension_l N W B R z G

/-- The resulting name explicitly recovers the *given* small filter,
stronger than the existence of some small generic in a factor theorem. -/
theorem factor_name (O : Cond_order_d N B R z) (T : Cond_order_d N Q S v)
    (gen : Generic_d N B R z G) (sm : Generic_d N Q S v (fun p => M.mem (e.map p) F))
    (bounded : M.MemberSubset F (e.map Q)) (j : FullMap E M)
    (fixed : ∀ a y, Gval_d N B R z G a y → j.map y=e.map a) (present : ∃ y, j.map y=F) :
    ∃ b p D τ K₀ S₀ e₀ C L V d f : N.Domain, G b ∧ G p ∧
      Nh_d W B R z b p Q S v D τ K₀ S₀ e₀ C L V d f ∧ Cbh_d I K₀ S₀ e₀ L V d f ∧
      ∀ q, M.mem (e.map q) F ↔ ∃ a, Check_d N b q a ∧ ∃ r, G r ∧ Mem_force_d N B R z r a τ := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨η,checks,full,inj⟩ := check_map_l O W gen hb
  have old q := fixed q (η q) ((gval_check_map_l O W gen hb η checks q _).mpr rfl)
  obtain ⟨y,yF⟩ := present
  obtain ⟨τ,_,ev⟩ := value_name_l y
  have hits q : E.mem (η q) y ↔ M.mem (e.map q) F := by rw [← old q,← yF,j.mem]
  have eqp : (fun q => E.mem (η q) y)=(fun q => M.mem (e.map q) F) := funext fun q => propext (hits q)
  have bound a (ay : E.mem a y) : E.mem a (η Q) := by
    apply j.mem.mp
    rw [old Q]
    apply bounded
    exact yF ▸ j.mem.mpr ay
  obtain ⟨p,D,A,S₀,e₀,C,L,V,d,f,hp,data,hom⟩ := gn_value_complete_l W O T gen hb ev η inj full checks (eqp.symm ▸ sm) bound
  refine ⟨b,p,D,τ,A,S₀,e₀,C,L,V,d,f,hb,hp,data,hom,fun q => (hits q).symm.trans ?_⟩
  constructor
  · intro h
    obtain ⟨a,ca,_,_⟩ := zf_check_l N W (gen.proper b hb).1 q
    exact ⟨a,ca,(qval_mem_forcing_l O W gen (checks q a ca) ev).mpr h⟩
  · rintro ⟨a,ca,h⟩
    exact (qval_mem_forcing_l O W gen (checks q a ca) ev).mp h

#print axioms factor_name
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
