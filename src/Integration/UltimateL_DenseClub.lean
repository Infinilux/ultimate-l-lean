import UltimateL_LevyRankBound
import UltimateL_ClubDecision
import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse

/-! # A club of correct readings below a stronger condition

For any bounded digit table and any starting condition, the sign,
larger bounded stage, condition, and closure operation are constructed.
The conclusion is stated entirely in the ground model. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy

section Decide
variable {M : Structure.{u}} (Z : M.Models ZF)
    {P U K D b τ : M.Domain}

theorem TableName.enlarge {Q : M.Domain} (nm : TableName (M := M) P K D b τ)
    (bounds : ∀ p z, Entry_d M p z D → M.mem p P) (incl : M.MemberSubset P Q) :
    TableName (M := M) Q K D b τ :=
  ⟨name_conditions_mono_l incl nm.1,nm.2.1,
    fun p z _ hz pz => nm.2.2 p z (bounds p z pz) hz pz⟩

include Z in
theorem decide_below (cnt : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    (ord : Cond_order_d M P U P) (hb : M.mem b P) (nm : Name_d M P τ) (o Y F T : M.Domain) :
    ∃ p d, M.mem p P ∧ Entry_d M p b U ∧ Decision (M := M) d P U o Y F T τ b p := by
  obtain ⟨enum,onto⟩ := cnt
  obtain ⟨G,g,gb⟩ := internal_generic_l ord enum onto hb
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hb))
  obtain ⟨k,ck⟩ := check_map Z ord g
  obtain ⟨x,v⟩ := name_value_l (R := U) (z := P) (U := G) nm
  let η : Env (extension_l M Z P U P G) 5 :=
    ⟨fun n => [k.map o,k.map Y,k.map F,k.map T,x].get n,fun _ => x⟩
  have existsSign : ∃ d, polarity d (Formula.satisfies η query) := by
    rcases Classical.em (Formula.satisfies η query) with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨d,sign⟩ := existsSign
  obtain ⟨q,gq,t₀,t₁,t₂,t₃,c₀,c₁,c₂,c₃,force⟩ :=
    (forcing_decision Z (o := o) (Y := Y) (F := F) (T := T) ord g k ck gb v d).mpr sign
  obtain ⟨p,gp,pq,pb⟩ := g.directed _ _ gq gb
  let ρ : Env M 5 := ⟨fun n => [t₀,t₁,t₂,t₃,τ].get n,fun _ => b⟩
  have checked {x t} (h : Check_d M b x t) := check_name_l M (check_range_l M Z) hb h
  have names : ∀ n, Name_d M P (ρ.bound n) :=
    Fin.cases (checked c₀) (Fin.cases (checked c₁) (Fin.cases (checked c₂)
      (Fin.cases (checked c₃) (Fin.cases nm (fun n => n.elim0)))))
  have proper := g.proper _ gp
  exact ⟨p,d,proper.1,pb,t₀,t₁,t₂,t₃,c₀,c₁,c₂,c₃,
    (forces_closed_regular_l ord Z (signedQuery d) (signed_closed d) ρ names).1 q p
      (g.proper _ gq).1 ⟨proper.1,proper.2,pq⟩ force⟩

end Decide

variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C

include w in
theorem bounded_above {K P U α p : c.M.Domain} (l : Levy Z c.w c.δ K P U)
    (ad : c.M.mem α c.δ) (hp : c.M.mem p P) :
    ∃ β C Q S, c.M.MemberSubset α β ∧ c.M.mem β c.δ ∧ Levy Z c.w β C Q S ∧ c.M.mem p Q := by
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  obtain ⟨θ,V,td,rV,pV⟩ := (ZF.v_limit_mem_l I Z w.rank lim.2.2 p).mp
    ((Levy.bounds c.C c.omega l c.woodin w.rank).1 p hp)
  have both : ∃ β, c.M.mem β c.δ ∧ c.M.MemberSubset θ β ∧ c.M.MemberSubset α β := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem td) (lim.1.mem ad) with eq | lt | gt
    · exact ⟨α,ad,eq ▸ (fun _ h => h),fun _ h => h⟩
    · exact ⟨α,ad,(lim.1.mem ad).transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨θ,td,fun _ h => h,(lim.1.mem td).transitive.memberSubset gt⟩
  obtain ⟨β,bd,tb,ab⟩ := both
  obtain ⟨C,Q,S,low⟩ := levy_exists Z c.w β
  exact ⟨β,C,Q,S,ab,bd,low,initial_at_rank c.C low l lim.1 (lim.1.mem bd) tb rV hp pV⟩

theorem small_support {β C P U : c.M.Domain} (low : Levy Z c.w β C P U)
    (bd : c.M.mem β c.δ) :
    ∃ W, c.M.mem W w.V ∧ c.M.MemberSubset P W ∧ ∀ X, c.M.MemberSubset X P → c.M.mem X W := by
  obtain ⟨_,_,hw,wd,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  have ps := carrier_mem_rank c.C low w.rank lim bd (hw.eq_l Z.1 c.omega ▸ wd)
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z P
  obtain ⟨θ,W,td,rW,qw⟩ := (ZF.v_limit_mem_l I Z w.rank lim.2.2 Q).mp
    (v_power_mem_l I w.rank lim ps pow)
  have tr := v_transitive_l I rW
  exact ⟨W,ZF.v_mem_l I Z rW w.rank td,tr.memberSubset
    (tr _ qw _ ((pow P).mpr fun _ h => h)),fun X h => tr _ qw _ ((pow X).mpr h)⟩


/-- A ground property. All tables, words, countable sets and filters are
objects of the original model. No forcing name occurs in the statement. -/
def ClubRead (R A : c.M.Domain) : Prop :=
  ∀ α B P U, Levy Z c.w α B P U → c.M.mem α c.δ →
  ∀ K, c.M.IsCartesianProduct I K c.w c.w →
  ∀ D, (∀ q z, Entry_d c.M q z D → c.M.mem q P) →
  ∀ b, c.M.mem b P →
    ∃ β C Q S p W V f d, c.M.MemberSubset α β ∧ c.M.mem β c.δ ∧
      Levy Z c.w β C Q S ∧ c.M.mem p Q ∧ c.M.MemberSubset b p ∧
      c.M.mem W w.V ∧ c.M.MemberSubset Q W ∧
      (∀ X, c.M.MemberSubset X Q → c.M.mem X W) ∧
      Fseq_space_d I c.w W V ∧ c.M.IsSetFunctionFromTo I f V W ∧
      ∀ L, c.M.MemberSubset L W → c.M.CardinalLessOrEqual I L c.w →
      Fs_closed_d I c.w f L → ∀ G r, Fragment (M := c.M) Q S L G →
      c.M.mem b G → c.M.mem p G → c.M.mem r R → GraphRead (M := c.M) K D G r →
        polarity d (c.M.mem r A)

theorem marked_club_read {R Γ B A σ : c.M.Domain}
    (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ)
    (pick : Marked (M := c.M) R Γ B A σ) :
    ClubRead c w R A := by
  have ub := ((good B).mp (marked_inputs Z pick).2.1).2
  obtain ⟨H,Y,F,T,S,pair,cover⟩ := parameter_trees c w real ub
  obtain ⟨C₀,P₀,U₀,high⟩ := levy_exists Z c.w c.δ
  intro α C P U low ad K prod D bounds b hb
  obtain ⟨τ,nm⟩ := table_name Z hb K D
  have inc := initial_carrier c.C low high ((v_ordinal_l I w.rank).transitive.memberSubset ad)
  obtain ⟨p,d,hp,pb,dec⟩ := decide_below Z c.count (Levy.poset Z high) (inc b hb)
    (nm.enlarge bounds inc).1 c.w Y F T
  obtain ⟨β,C',Q,U',ab,bd,mid,pq⟩ := bounded_above c w high ad hp
  have n := nm.enlarge bounds (initial_carrier c.C low mid ab)
  obtain ⟨W,sw,sub,pow⟩ := small_support c w mid bd
  obtain ⟨V,words⟩ := ZF.fseq_space_exists_l I Z c.omega W
  obtain ⟨f,fn,correct⟩ := club_decision c w pair cover good pick high mid bd sub pow prod n
    dec sw pq words
  exact ⟨β,C',Q,U',p,W,V,f,d,ab,bd,mid,pq,((high.order _ _).mp pb).2.2,
    sw,sub,pow,words,fn,correct⟩

theorem selected_club_read {R Γ σ : c.M.Domain}
    (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ)
    (seed : Seed (M := c.M) Γ R σ) :
    SingleTest Z seed (ClubRead c w R) := by
  intro b hb a sel
  exact marked_club_read c w real good (marked_of_selected Z seed hb sel)

end UltimateL.Intro.WeakCollapse
