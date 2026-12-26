import UltimateL_SeedRead

/-! # Club correctness of bounded collapse decisions

For a decision on the full collapse, fix a bounded collapse containing
the deciding condition. A single finitary closure operation works for
all countable fragments and all filters on those fragments. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.CollapseTrace UltimateL.Sealing.Levy
variable {M : Structure.{u}}

set_predicate Wrong / wrong_m (P U b p K D R A z L) in M :=
  ⟪∃ G r, Fragment(P,U,L,G) ∧ b ∈ G ∧ p ∈ G ∧ r ∈ R ∧
    GraphRead(K,D,G,r) ∧ (r ∈ A ↔ p ∈ z)⟫

set_predicate WrongOn / wrongOn_m (P U b p K D R A z X) in M :=
  ⟪∀ L ∈ X, Wrong(P,U,b,p,K,D,R,A,z,L)⟫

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
local_alias "i" => a.i.map
variable {R Γ B A σ H Y F T S K₀ P₀ U₀ : c.M.Domain}
    (pair : GroundPair Z c.w R B H Y F T S)
    (cover : Cr_force_cover_d (M := c.M) w.P w.U c.w Y F T S)
    (good : TopGamma (M := c.M) c.w R Γ)
    (pick : Marked (M := c.M) R Γ B A σ)
    (high : Levy Z c.w c.δ K₀ P₀ U₀)
    {β C P U W K D b τ p z : c.M.Domain}
    (low : Levy Z c.w β C P U) (bd : c.M.mem β c.δ)
    (sub : c.M.MemberSubset P W)
    (pow : ∀ X, c.M.MemberSubset X P → c.M.mem X W)
    (prod : c.M.IsCartesianProduct I K c.w c.w)
    (name : TableName (M := c.M) P K D b τ)
    {d : Bool} (decision : Decision (M := c.M) d P₀ U₀ c.w Y F T τ b p)
    (bit : polarity d (¬ c.M.mem p z))

include pair cover good pick high low bd sub pow prod name decision bit in
theorem seed_correct {L : N.Domain} (seed : OnSeed c w a W L) :
    ¬ Wrong (M := N) (j P) (j U) (j b) (j p) (j K) (j D) (j R) (j A) (j z) L := by
  rintro ⟨G,r,frag,gb,gp,hr,read,bad⟩
  have el : Elementary j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  have mem (x y) := mem_iff (j := j) el x y
  have ord := Levy.poset Z low
  have gen := seed_generic c w a seed sub pow frag ord gb
  let s : InitialGeneric c.C c.w c.δ :=
    ⟨β,C,P,U,low,(v_ordinal_l I w.rank).mem bd,bd,_,gen⟩
  have vis : Visible c w a s := visible_trace c w a P G
  have hb : s.filter b := ⟨(mem _ _).mpr (frag.1 _ gb).2,gb⟩
  have hp : s.filter p := ⟨(mem _ _).mpr (frag.1 _ gp).2,gp⟩
  have re := countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a pair.1
  have fx := fn0_of_function_l (ZF.modelsKP ZE) ((re.2 (i r)).mp (a.i.mem.mpr hr))
  rw [(Measure.copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1] at fx
  have named := seed_value c w a seed sub pow frag prod read name gb ord fx
  have correct := (visible_decision c w a pair cover good pick high (s := s) fx named hb vis d).mpr
    ⟨s,vis,⟨fun _ h => h,fun _ _ => Iff.rfl⟩,p,hp,decision⟩
  have eq : E.mem (i r) (i (j A)) ↔ c.M.mem p z :=
    a.i.mem.trans (bad.trans (mem _ _).symm)
  cases d
  · exact bit (fun no => correct (eq.mpr no))
  · exact bit (eq.mp correct)

include pair cover good pick high low bd sub pow prod name decision bit in
theorem wrong_nonstationary (sw : c.M.mem W w.V) {X V : c.M.Domain}
    (bad : WrongOn (M := c.M) P U b p K D R A z X) :
    ¬ Cs_stationary_d I c.w W V X := by
  intro stat
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := c.woodin
  have un := Fs_stationary_d.union_l I Z c.omega stat.1
  obtain ⟨pw,hpw⟩ := ZF.exists_powerSet Z W
  have small := v_subset_mem_l I w.rank (v_power_mem_l I w.rank reg.isLimitOrdinal sw hpw)
    (show c.M.MemberSubset X pw from fun y hy => (hpw y).mpr (stat.1.2.1 y hy))
  have hx := (w.carrier X).mpr ⟨⟨small,W,V,un,stat.1⟩,stat.2⟩
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨J,g,gx⟩ := internal_generic_l O enum onto hx
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) w.P (h ▸ hx))
  let v : Window c := ⟨w.V,w.rank,w.P,w.U,w.carrier,w.order,J,g⟩
  let a' := actualTower c.C v.order v.generic c.omega c.woodin v.rank v.carrier
  obtain ⟨L,seed,hl⟩ := accepted_seed c v a' sw un gx
  have el : Elementary a'.j := countable_elementary c.C v.order v.generic c.omega v.rank v.carrier a'
  let ρ : Env c.M 10 := ⟨fun n => [P,U,b,p,K,D,R,A,z,X].get n,fun _ => P⟩
  have zn := ZFC.models_zf_l (ft_models_zfc_l c.C c.omega v.rank
    (Ct_carrier_d.refines_l I v.carrier) v.order v.generic)
  have up := (wrongOn_sat_l zn.1 (image_env_l a'.j ρ) (.bound 0) (.bound 1)
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).mp
    ((el _ (wrongOn_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ρ).mp
      ((wrongOn_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).mpr bad))
  exact seed_correct c v a' pair cover good pick high low bd sub pow prod name decision bit seed
    (up L hl)


include pair cover good pick high low bd sub pow prod name decision in
theorem club_decision (sw : c.M.mem W w.V) (hp : c.M.mem p P)
    {V : c.M.Domain} (words : Fseq_space_d I c.w W V) :
    ∃ f, c.M.IsSetFunctionFromTo I f V W ∧
      ∀ L, c.M.MemberSubset L W → c.M.CardinalLessOrEqual I L c.w →
      Fs_closed_d I c.w f L → ∀ G r, Fragment (M := c.M) P U L G →
      c.M.mem b G → c.M.mem p G → c.M.mem r R → GraphRead (M := c.M) K D G r →
        polarity d (c.M.mem r A) := by
  have zz : ∃ z, polarity d (¬ c.M.mem p z) := by
    cases d
    · exact ⟨P,fun no => no hp⟩
    · exact ⟨p,KP.mem_irrefl_d (ZF.modelsKP Z) p⟩
  obtain ⟨flag,sign⟩ := zz
  have zf := Z
  obtainₛ X,bad := ⟪L ∈ 𝒫(W) | Formula.satisfies_cardinalLessOrEqual_iff(L,c.w) ∧
    Wrong(P,U,b,p,K,D,R,A,flag,L)⟫ using I
  have all : WrongOn (M := c.M) P U b p K D R A flag X :=
    fun L hL => ((bad L).mp hL).2.2
  have ns := wrong_nonstationary c w pair cover good pick high low bd sub pow prod name
    decision sign sw (V := V) all
  have choose : ∃ f, c.M.IsSetFunctionFromTo I f V W ∧
      ∀ L, c.M.mem L X → ¬ Fs_closed_d I c.w f L := by
    apply Classical.byContradiction
    intro fail
    have hit (f) (hf : c.M.IsSetFunctionFromTo I f V W) :
        ∃ L, c.M.mem L X ∧ Fs_closed_d I c.w f L := by
      apply Classical.byContradiction
      intro never
      exact fail ⟨f,hf,fun L hL closed => never ⟨L,hL,closed⟩⟩
    obtain ⟨f,fn,_⟩ := fn0_constant_l (ZF.modelsKP Z) (A := V) (sub p hp)
    obtain ⟨L,hL,_⟩ := hit f (fn0_function_l (ZF.modelsKP Z) fn)
    exact ns ⟨⟨words,fun y hy => ((bad y).mp hy).1,⟨L,hL⟩,hit⟩,
      fun y hy => ((bad y).mp hy).2.1⟩
  obtain ⟨f,fn,avoid⟩ := choose
  refine ⟨f,fn,?_⟩
  intro L hL cnt closed G r frag hb hg hr read
  apply Classical.byContradiction
  intro no
  refine avoid L ((bad L).mpr ⟨hL,cnt,G,r,frag,hb,hg,hr,read,?_⟩) closed
  cases d
  · exact ⟨fun _ => Classical.byContradiction sign,fun _ => Classical.byContradiction no⟩
  · exact ⟨fun h => (no h).elim,fun h => (sign h).elim⟩

end UltimateL.Intro.WeakCollapse
