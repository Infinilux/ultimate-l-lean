import RouteAReadyTiles
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.RouteAOriginal.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure ReadyMenu (Cs w Ops R : M.Domain) : Prop where
  ord : Served Cs w Ops R ordTile ordTileCl
  suc : Served Cs w Ops R (rt_exists_m 1 sucTile) ((rt_exists_closed_l sucTile).mpr sucTileCl)
  ja : Served Cs w Ops R (rt_exists_m 2 jaTile) ((rt_exists_closed_l jaTile).mpr jaTileCl)
  cover : Served Cs w Ops R (rt_exists_m 3 coverTile) ((rt_exists_closed_l coverTile).mpr coverTileCl)
  basis : Served Cs w Ops R (rt_exists_m 5 basisTile) ((rt_exists_closed_l basisTile).mpr basisTileCl)

private def eo {A : Structure.{0}} (x : A.Domain) : Env A 1 := ⟨fun _ => x,fun _ => x⟩
private def et {A : Structure.{0}} (x y : A.Domain) : Env A 2 := ⟨fun i => [x,y].get i,fun _ => x⟩

/-- Actual, unaltered three-conjunct project readiness for the collapsed T.
Only the five finite formula families in ReadyMenu are needed. Neither
T nor the source U is assumed to satisfy KP (or any Collection). -/
theorem ready_under_collapse {U H T P Cs w Ops R h0 S : M.Domain}
    (sys : System Z U H T P Cs w Ops R h0) (ut : M.TransitiveSet U)
    (stock : ReadyMenu Cs w Ops R) (real : Baire_d J w R) (rS : M.mem R S)
    (sfix : Rd_entry_d S S P) (wfix : Rd_entry_d w w P) (rfix : Rd_entry_d R R P)
    (old : GhReadyAt S U (sys.sub _ (sys.iso.function.bound_l sfix).1)) :
    GhReadyAt S T (sys.iso.function.bound_l sfix).2 := by
  let su := sys.sub _ (sys.iso.function.bound_l sfix).1
  let st := (sys.iso.function.bound_l sfix).2
  let nu : Nonempty {x // M.mem x U} := ⟨⟨S,su⟩⟩
  let nt : Nonempty {x // M.mem x T} := ⟨⟨S,st⟩⟩
  let A := rt_model_l U nu
  let B := rt_model_l T nt
  let s : A.Domain := ⟨S,su⟩
  let s' : B.Domain := ⟨S,st⟩
  let ex := rt_model_ext_l Z.1 ut nu
  let ex' := rt_model_ext_l Z.1 sys.tt nt
  have lift (y : B.Domain) : ∃ x : A.Domain,Rd_entry_d x.val y.val P := by
    obtain ⟨x,xy⟩ := sys.iso.onto y.val y.property
    exact ⟨⟨x,sys.sub _ (sys.iso.function.bound_l xy).1⟩,xy⟩
  have ordinal {x : A.Domain} {y : B.Domain} (p : Rd_entry_d x.val y.val P) : KP.Ord0_d x ↔ KP.Ord0_d y :=
    (KP.ord0_native_sat_l ex (eo x) (.bound 0)).symm.trans
      ((native_literal Z sys ut nu nt ordTile ordTileCl ordTileD stock.ord (eo x) (eo y)
        (fun _ => p)).trans (KP.ord0_native_sat_l ex' (eo y) (.bound 0)))
  have gen {a v : A.Domain} {a' v' : B.Domain}
      (pa : Rd_entry_d a.val a'.val P) (pv : Rd_entry_d v.val v'.val P)
      (yes : ∃Y,Ja_value_d v a Y) : ∃Y, Ja_value_d v' a' Y :=
    (jaTile_read (et a' v')).mp (native_positive Z sys ut nu nt jaTile jaTileCl jaTileD stock.ja
       (et a v) (et a' v') (Fin.cases pa (Fin.cases pv (fun i=>i.elim0))) ((jaTile_read (et a v)).mpr yes))
  have wu := sys.sub _ (sys.iso.function.bound_l wfix).1
  have wt := (sys.iso.function.bound_l wfix).2
  let wA : A.Domain := ⟨w,wu⟩
  let wB : B.Domain := ⟨w,wt⟩
  let rA : A.Domain := ⟨R,ut S su R rS⟩
  let rB : B.Domain := ⟨R,sys.tt S st R rS⟩
  refine ⟨⟨?_,?_,?_⟩,⟨rfl,?_⟩,?_⟩
  · obtain ⟨z,hz,zw⟩ := real.1.1.1
    exact ⟨⟨z,sys.tt w wt z zw⟩,fun t => hz t.val⟩
  · intro a' oa'
    obtain ⟨a,pa⟩ := lift a'
    obtain ⟨suc,yes⟩ := old.1.2.1 a ((ordinal pa).mpr oa')
    exact ⟨(sucTile_read ex' (eo a')).mp (native_positive Z sys ut nu nt sucTile sucTileCl sucTileD
       stock.suc (eo a) (eo a') (fun _ => pa) ((sucTile_read ex (eo a)).mpr suc)),
       gen (v:=s) (v':=s') pa sfix yes⟩
  · intro x'
    obtain ⟨x,px⟩ := lift x'
    exact (coverTile_read ex' (et x' s')).mp (native_positive Z sys ut nu nt coverTile coverTileCl
      coverTileD stock.cover (et x s) (et x' s') (Fin.cases px (Fin.cases sfix (fun i=>i.elim0)))
      ((coverTile_read ex (et x s)).mpr (old.1.2.2 x)))
  · intro v' a' oa'
    obtain ⟨a,pa⟩ := lift a'
    obtain ⟨v,pv⟩ := lift v'
    exact gen pa pv (old.2.1.2 v a ((ordinal pa).mpr oa'))
  · intro u Y _ hu hY
    have eqw : u = wB := hu.eq_l ex' (rt_omega_l sys.tt nt Z.1 wB real.1)
    subst u
    have eqr : Y = rB := by
      apply ex'.eq_of_same_members
      intro t
      have hf := (rt_fn_l sys.tt nt Z.1 wB wB t)
      exact (hY t).trans (hf.trans ((⟨fn0_function_l K,fn0_of_function_l K⟩ : Fn0_d w w t.val ↔ _).trans
         (real.2 t.val).symm))
    subst Y
    have yes := old.2.2 wA rA rS (rt_omega_l ut nu Z.1 wA real.1) (fun t =>
       (real.2 t.val).trans ((⟨fn0_of_function_l K,fn0_function_l K⟩ : _ ↔ Fn0_d w w t.val).trans
          (rt_fn_l ut nu Z.1 wA wA t).symm))
    exact (basisTile_read ex' (et wB rB)).mp (native_positive Z sys ut nu nt basisTile basisTileCl
      basisTileD stock.basis (et wA rA) (et wB rB) (Fin.cases wfix (Fin.cases rfix (fun i=>i.elim0)))
      ((basisTile_read ex (et wA rA)).mpr yes))

#print axioms ready_under_collapse
end UltimateL.RouteA
