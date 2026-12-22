import UltimateL_CaptureStationary
import UltimateL_CaptureNamed

/-!
# Supercompactness suffices for Poveda's extension lemma

We need only a transitive copy of a large rank in the target model, not
a transitive inclusion of the entire target into the source universe.
The seed construction obtains that copy in the actual ultrapower.
-/
namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    {k : Kind} {ω κ R b B E a S X A θ D T G W : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}

local notation "pairs(" C ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


variable {C : M.Models ZFC}
local notation "I₀" => pairs(C)

theorem CutCopy.numerals {j c : M.Domain → N.Domain} {s W' π σ : N.Domain}
    (d : CutCopy M N T j s W' π σ c) (K : M.Models KP) (L : N.Models KP)
    {n : Nat} {x : M.Domain} {y : N.Domain} (xt : M.mem x T)
    (hx : Num_d n x) (hy : Num_d n y) :
    c x = y := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    apply L.1.eq_of_same_members
    intro z
    constructor
    · intro hz
      obtain ⟨w,wx,rfl⟩ := (d.at_mem xt _).mp hz
      obtain ⟨i,wi⟩ := (num_members_l K.1 hx).mp wx
      obtain ⟨t,ti⟩ := num_exists_l L i.val
      rw [ih i.val i.isLt (d.source _ xt _ wx) wi ti]
      exact (num_members_l L.1 hy).mpr ⟨i,ti⟩
    · intro hz
      obtain ⟨i,zi⟩ := (num_members_l L.1 hy).mp hz
      obtain ⟨t,ti⟩ := num_exists_l K i.val
      have tx := (num_members_l K.1 hx).mpr ⟨i,ti⟩
      exact (d.at_mem xt _).mpr ⟨t,tx,ih i.val i.isLt (d.source _ xt _ tx) ti zi⟩

theorem CutCopy.omega_std {j c : M.Domain → N.Domain} {s W' π σ : N.Domain}
    (d : CutCopy M N T j s W' π σ c) (K : M.Models KP) (L : N.Models KP)
    (wt : M.mem ω T) (std : Omega_std_d ω) : Omega_std_d (c ω) := by
  intro x hx
  obtain ⟨y,yw,rfl⟩ := (d.at_mem wt _).mp hx
  obtain ⟨n,he⟩ := std _ yw
  obtain ⟨t,ti⟩ := num_exists_l L n
  rw [d.numerals K L (d.source _ wt _ yw) he ti]
  exact ⟨n,ti⟩

/-- The small family of nonextendible subsets is nonstationary. -/
theorem supercompact_nonstationary
    (sc : Intro.SupercompactAt I₀ κ)
    (top : V_d I₀ θ T) (lim : M.IsLimitOrdinal θ) (bt : M.mem B T)
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I₀ κ) (strong : M.IsStrongLimitCardinal I₀ κ)
    (vr : V_d I₀ κ R) (pow : M.IsPowerSetOf B R)
    (vb : V_d I₀ b B) (wb : Sub M W B)
    (pred : TowerPredense I₀ k ω R E)
    (bad : NativeBad I₀ k ω κ B W E a) :
    ¬Fs_stationary_d I₀ ω B S a := by
  intro stat
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  have rb : Sub M R B := fun x hx => (pow x).mpr (v_transitive_l I₀ vr x hx)
  have kb : M.mem κ B := (pow κ).mpr (fun _ h => ZF.v_ordinal_mem_l I₀ Z vr h)
  obtain ⟨PB,pw⟩ := ZF.exists_powerSet Z B
  have at' := v_subset_mem_l I₀ top (v_power_mem_l I₀ top lim bt pw)
    (B := a) (fun t ht => (pw _).mpr (stat.2.1 _ ht))
  obtain ⟨N,CN,j,s,h⟩ := supercompact_seed C sc T
  let ZN := ZFC.models_zf_l CN
  let L := ZF.modelsKP ZN
  let J := kp_pair_l L
  obtain ⟨W',π,σ,c,d⟩ := h.cut (v_transitive_l I₀ top)
  have rt := d.source _ bt R ((pow R).mpr (fun _ hx => hx))
  have dt := d.source _ bt _ kb
  have wr := ZF.v_ordinal_mem_l I₀ Z vr above
  have wt := d.source _ rt _ wr
  have el : Elementary M N j := h.el
  have oldRank := d.rank Z ZN top lim dt rt vr
  have moved := d.moved h sc vr rt dt
  obtain ⟨f,ff,restrict⟩ := d.restriction ZN h bt
  have map : ∀ x, M.mem x B → ∀ y, N.PairMember J (c x) y f ↔ j x = y := by
    intro x xb y
    have xt := d.source _ bt _ xb
    have e := (d.collapse.converse _ _).mpr (d.graph x xt)
    exact ⟨fun he => d.collapse.inverse_eq e ((restrict _ _).mp he).2,
      fun eq => (restrict _ _).mpr ⟨(d.mem xt bt).mpr xb,eq ▸ e⟩⟩
  have rb₀ := (d.sub rt bt).mpr rb
  have crit : N.PairMember J (c κ) (j κ) f := (map κ kb _).mpr rfl
  have fixed : ∀ x, N.mem x (c R) → N.PairMember J x x f := by
    intro x hx
    obtain ⟨a',ar,rfl⟩ := (d.at_mem rt _).mp hx
    exact (map _ (rb _ ar) _).mpr (d.fixed h sc vr rt ar).symm
  have reflects : ∀ x y u v, N.PairMember J x y f → N.PairMember J u v f →
      N.mem y v → N.mem x u := by
    intro x y u v e e' yv
    obtain ⟨x',xb,rfl⟩ := (d.at_mem bt _).mp (ff.input_mem_of_pairMember e)
    obtain ⟨u',ub,rfl⟩ := (d.at_mem bt _).mp (ff.input_mem_of_pairMember e')
    rw [← (map _ xb _).mp e,← (map _ ub _).mp e'] at yv
    exact (d.mem (d.source _ bt _ xb) (d.source _ bt _ ub)).mpr ((el.mem _ _).mp yv)
  have ωeq := d.fixed h sc vr rt wr
  have nw := el.omega hw
  have nr := el.regular K L reg
  have nv := el.rank K L vr
  have bv := v_power_mem_l J nv nr.isLimitOrdinal
    (ZF.v_mem_l J ZN oldRank nv moved) (d.power Z ZN top rt bt pow)
  obtain ⟨P,_,tower⟩ := tower_exists CN k nw nr.isLimitOrdinal nv
  have nwstd : Omega_std_d (j ω) := ωeq ▸ d.omega_std K L wt std
  have small : ∀ m, M.mem m a → Small I₀ k ω κ m := fun m hm => ((bad m).mp hm).2.1
  obtain ⟨ap,ua⟩ := d.old_condition Z ZN top lim hw wt bt at'
    (ωeq.symm ▸ nw) nv nr.isLimitOrdinal bv (ωeq.symm ▸ tower.carrier) stat small
  have nb := v_transitive_l J (el.rank K L vb)
  obtain ⟨S',F,_,fg,internal⟩ := scalar_elementarity J CN nw nb
    ⟨j κ, (el.mem _ _).mpr kb⟩ (el.sub wb)
  obtain ⟨p,hp⟩ := KP.exists_pair L F f
  obtain ⟨A,D,T',G,Q,ta,pa,bA,sk,seq,prod,_⟩ := large_skolem J CN nw F p (j B)
  have fa := ta _ pa f ((hp _).mpr (Or.inr rfl))
  have Fa := ta _ pa F ((hp _).mpr (Or.inl rfl))
  obtain ⟨m,H,Y,ma,eh,fh,tr,_,sy,ext,cap⟩ := target_witness CN nw ((el.mem _ _).mpr above) nr
    (el.strongLimit K L strong) oldRank nv rb₀ (el.sub rb) bA ta
    sk seq prod tower.carrier (el.predense K L pred) ap ua fa ff crit reflects fixed Fa
  obtain ⟨z,za,rfl⟩ := (d.at_mem at' _).mp ma
  have zt := d.source _ at' _ za
  obtain ⟨mb,sm,no⟩ := (bad _).mp za
  apply no
  apply (native_image el K L k ω κ B W E z).mp
  refine ⟨Y,internal Y tr.right (closed_trace L nwstd ta eh fh fg tr),sy,ext _ ?_,cap⟩
  have ini : ∀ ν, M.mem ν κ → ∀ y, N.mem y (j ν) → ∃ x, j x = y := by
    intro ν nk y yn
    have lt : M.CardinalLess I₀ ν κ :=
      ⟨ZF.exists_inclusionInjection Z I₀ (reg.isCardinal.1.transitive ν nk),
        reg.isCardinal.2 ν nk⟩
    obtain ⟨x,_,eq⟩ := (h.full ν lt y).mp yn
    exact ⟨x,eq⟩
  intro y
  rw [el.small_image K L Z reg.isCardinal.1 above ini sm]
  constructor
  · rintro ⟨x,xz,eq⟩
    exact ⟨c x,(d.at_mem zt _).mpr ⟨x,xz,rfl⟩,(map _ (mb _ xz) _).mpr eq⟩
  · rintro ⟨x,xz,e⟩
    obtain ⟨w,wz,rfl⟩ := (d.at_mem zt _).mp xz
    exact ⟨w,wz,(map _ (mb _ wz) _).mp e⟩

open UltimateL.CoveringInternal
local notation "Z₀" => ZFC.models_zf_l C

/-- Lemma 2.8 for the named high side, in either tower, in any
ω-standard model of ZFC. No external embedding data are assumed. -/
theorem lemma_2_8_supercompact {a : Parameters M} (std : Omega_std_d a.omega)
    (sc : Intro.SupercompactAt I₀ a.delta) (data : a.Data I₀) : CaptureLift a I₀ := by
  intro E pred below X hx ex
  have hw := data.towerData.omega
  have vr := data.towerData.rank
  have dx : M.mem a.delta X := hx.2.1 _ (by simp [Parameters.highNames])
  obtain ⟨V,_,_,p⟩ := (Parameters.Data.posets C data).2
  have va := data.highRank
  have ta := v_transitive_l I₀ va
  have ox := omega_named Z₀ va hw (ta _ (hx.1.1 _ dx) _ data.above) hx.1
  obtain ⟨rx,F,fx,_,levels⟩ := high_named_hierarchy C data hx
  obtain ⟨b,ob,suc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z₀) (v_ordinal_l I₀ vr)
  obtain ⟨B,vb⟩ := ZF.v_exists_l I₀ Z₀ ob
  have db : M.mem a.delta b := (suc _).mpr (Or.inr (fun _ => Iff.rfl))
  have pow := ZF.v_successor_l I₀ Z₀ vr vb suc
  have rb : Sub M a.towerRank B := fun t h => (pow t).mpr (v_transitive_l I₀ vr _ h)
  have ba := v_power_mem_l I₀ va p.limit (hx.1.1 _ rx) pow
  have bx := power_mem (ZF.modelsKP Z₀) ta hx.1 rx ba pow
  obtain ⟨S,seq⟩ := ZF.fseq_space_exists_l I₀ Z₀ hw B
  have sx := sequences_named Z₀ va p.limit hw (hx.1.1 _ ox) hx.1 bx seq
  obtain ⟨H,nat⟩ := native_bad_exists I₀ Z₀ a.kind a.omega a.delta B a.towerRank E
  have ns := supercompact_nonstationary (S := S) (C := C) sc va p.limit ba hw std data.above data.regular
    (inaccessible C sc).2.1 vr pow vb rb pred nat
  obtain ⟨D,bad⟩ := local_bad_exists I₀ Z₀ a.kind a.omega a.delta B F E
  have dn := local_nonstationary Z₀ hw vr (v_transitive_l I₀ vb) rb levels bad nat ns
  have named := local_bad_named Z₀ va p.limit hx.1 ox dx bx fx ex bad
  obtain ⟨J,tr⟩ := KP.intersection_exists_d (ZF.modelsKP Z₀) X B
  have tj : Trace M X B J := tr
  have out := trace_outside_nonstationary C va p.limit hx.1 std seq
    ⟨a.delta,ZF.v_ordinal_mem_l I₀ Z₀ vb db⟩ (fun t h => ((bad t).mp h).1) dn named sx bx tj
  have good : LocalGood I₀ a.kind a.omega a.delta B F E J := by
    apply Classical.byContradiction
    intro no
    exact out ((bad J).mpr ⟨tj.right,hx.2.2.mono Z₀ tj.left,no⟩)
  obtain ⟨U,cu,su,tu,cap⟩ := good
  obtain ⟨Y,hy,ext,caught⟩ := local_capture_lift (C := C) (names := a.highNames)
    hw std data.above data.regular vb vr db (ta _ ba) below va p.limit p.coded p.well
    ⟨hx.1.agree p.agrees,hx.2⟩ tj ⟨U,cu,su,(localEnd_iff Z₀ vr rb levels).mp tu,cap⟩ ox rx pow
  exact ⟨Y,⟨hy.1.agree (fun x hx y hy => (p.agrees x hx y hy).symm),hy.2⟩,ext,caught⟩

end UltimateL.CaptureModel
