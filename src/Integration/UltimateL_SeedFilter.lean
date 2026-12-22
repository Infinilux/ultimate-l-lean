import UltimateL_CollapseDecisions
import YesMetaZFC.SetTheory.Stationary.CountableTowerSeed

/-! # Pulling filters on the stationary tower seed back to the ground

The seed is exactly the pointwise image of its support. A filter on this
fragment need only meet dense sets that are elements of the fragment.
The resulting ground-generic filter is visible in the tower extension. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Measure UltimateL.Sealing.Levy

open UltimateL.CollapseTrace
variable {M : Structure.{u}}

set_predicate Fragment / fragment_m (P U L G) in M :=
  ⟪(∀ p ∈ G, p ∈ L ∧ p ∈ P) ∧
    (∀ p ∈ G, ∀ q ∈ L, q ∈ P → entry_sat_l(p,q,U) → q ∈ G) ∧
    (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, entry_sat_l(r,p,U) ∧ entry_sat_l(r,q,U)) ∧
    ∀ D ∈ L, dense_set_sat_l(P,U,P,D) → ∃ q ∈ G, q ∈ D⟫

variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN

local_alias "j" => a.j

def OnSeed (W : c.M.Domain) (L : N.Domain) : Prop :=
  ∀ q, N.mem q L ↔ ∃ x, c.M.mem x W ∧ j x = q

theorem accepted_seed {W B : c.M.Domain} (sw : c.M.mem W w.V)
    (un : c.M.IsUnionOf W B) (gb : w.J B) :
    ∃ L, OnSeed c w a W L ∧ N.mem L (j B) := by
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := c.woodin
  obtain ⟨v,_,_,_,_,members,read⟩ := ct_generic_seed_l c.C c.omega reg.isLimitOrdinal
    w.rank w.carrier w.order w.generic sw
  have points (p) (hp : w.J p) : ∃ z, c.M.mem z p := by
    obtain ⟨_,_,_,_,stat⟩ := ((w.carrier p).mp (w.generic.proper p hp).1).1
    exact stat.2.2.1
  refine ⟨ft_class_l Z w.order w.generic v,?_,
    (read B (w.generic.proper B gb).1 un _ (a.image B)).mpr gb⟩
  intro q
  refine (members q).trans ⟨?_,?_⟩
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx,(ft_image_eq_l Z w.order w.generic points (a.image x) eq).mpr rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,a.image x⟩

theorem visible_trace (P : c.M.Domain) (G : N.Domain) :
    ∃ H : E.Domain, ∀ y, E.mem y H ↔
      ∃ p, (c.M.mem p P ∧ N.mem (j p) G) ∧ a.e.map p = y := by
  obtain ⟨B,fn,read⟩ := Measure.restriction c.C w.order w.generic a c.omega c.woodin
    w.rank w.carrier P
  let Q := a.e.map P
  let K := a.i.map G
  have z := ZE
  obtainₛ H,h := ⟪x ∈ Q | ∃ t ∈ K, rd_entry0_sat_l(x,t,B)⟫
  refine ⟨H,fun y => (h y).trans ⟨?_,?_⟩⟩
  · rintro ⟨hy,t,ht,yt⟩
    obtain ⟨p,hp,rfl⟩ := (a.e.full P y).mp hy
    have eq := (fn0_function_l (ZF.modelsKP ZE) fn).1.2 _ _ _ yt (read p hp)
    exact ⟨p,⟨hp,a.i.mem.mp (eq ▸ ht)⟩,rfl⟩
  · rintro ⟨p,⟨hp,hg⟩,rfl⟩
    exact ⟨a.e.mem.mpr hp,_,a.i.mem.mpr hg,read p hp⟩

variable {P U W : c.M.Domain} {L G : N.Domain}
    (seed : OnSeed c w a W L) (sub : c.M.MemberSubset P W)
    (pow : ∀ D, c.M.MemberSubset D P → c.M.mem D W)
    (frag : Fragment (M := N) (j P) (j U) L G)

include seed sub pow frag in
theorem seed_generic (ord : Cond_order_d c.M P U P)
    {p : c.M.Domain} (gp : N.mem (j p) G) :
    Generic_d c.M P U P fun q => c.M.mem q P ∧ N.mem (j q) G := by
  have el : Elementary j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  have mem (x y) := mem_iff (j := j) el x y
  have ent (x y) : Entry_d c.M x y U ↔ Entry_d N (j x) (j y) (j U) := by
    let ρ : Env c.M 3 := ⟨fun n => [x,y,U].get n,fun _ => x⟩
    exact (entry_sat_l c.M Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((el _ (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
        (entry_sat_l N ZN.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)))
  have proper (x) (h : c.M.mem x P) : x ≠ P := fun eq =>
    KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ h)
  refine ⟨fun x hx => ⟨hx.1,proper x hx.1⟩,
    ⟨p,(mem _ _).mpr (frag.1 _ gp).2,gp⟩,?_,?_,?_⟩
  · intro x y hx hy xy
    exact ⟨hy,frag.2.1 _ hx.2 _ ((seed _).mpr ⟨_,sub _ hy,rfl⟩)
      ((mem _ _).mp hy) ((ent _ _).mp xy)⟩
  · intro x y hx hy
    obtain ⟨z,hz,zx,zy⟩ := frag.2.2.1 _ hx.2 _ hy.2
    obtain ⟨r,_,rfl⟩ := (seed z).mp (frag.1 _ hz).1
    exact ⟨r,⟨(mem _ _).mpr (frag.1 _ hz).2,hz⟩,(ent _ _).mpr zx,(ent _ _).mpr zy⟩
  · intro x hx D hd
    obtain ⟨B,dense,read⟩ := dense_globalize_l Z ord hx.1 hd
    let ρ : Env c.M 3 := ⟨fun n => [P,U,B].get n,fun _ => P⟩
    have up : Dense_set_d N (j P) (j U) (j P) (j B) :=
      (dense_set_sat_l N ZN.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 0) (.bound 2)).mp
        ((el _ (dense_set_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).mp
          ((dense_set_sat_l c.M Z.1 ρ (.bound 0) (.bound 1) (.bound 0) (.bound 2)).mpr dense))
    have bw := pow B fun q h => (dense.1 q h).1
    obtain ⟨q,hq,hb⟩ := frag.2.2.2 _ ((seed _).mpr ⟨B,bw,rfl⟩) up
    obtain ⟨y,_,rfl⟩ := (seed q).mp (frag.1 _ hq).1
    obtain ⟨hy,_,alt⟩ := (read y).mp ((mem _ _).mpr hb)
    refine ⟨y,⟨hy,hq⟩,(alt.resolve_left ?_).2⟩
    obtain ⟨z,hz,zy,zx⟩ := frag.2.2.1 _ hq _ hx.2
    obtain ⟨r,_,rfl⟩ := (seed z).mp (frag.1 _ hz).1
    have hr := (mem _ _).mpr (frag.1 _ hz).2
    exact fun no => no ⟨r,⟨hr,proper r hr,(ent _ _).mpr zy⟩,(ent _ _).mpr zx⟩

end UltimateL.Intro.WeakCollapse
