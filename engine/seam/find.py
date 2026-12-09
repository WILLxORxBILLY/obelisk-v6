import urllib.request,urllib.parse,re,time
ts={"kim_modcomm":"Chiral central charge from a single wave function",
"zou_modcomm_cft":"Modular commutators in conformal field theory",
"fan_ent_dynamics":"From entanglement generated dynamics to the gravitational anomaly and chiral central charge",
"kapustin_relative":"Thermal Hall conductance and a relative topological invariant of gapped two-dimensional systems",
"stone_grav":"Gravitational anomalies and thermal Hall effect in topological insulators",
"qkl":"General relationship between the entanglement spectrum and the edge state spectrum of topological quantum states",
"fraenkel_goldstein":"Extensive long-range entanglement in a nonequilibrium steady state",
"sharma_rabani":"Landauer current and mutual information",
"elv2010":"Entropy production as correlation between system and reservoir",
"ptaszynski_esposito":"Entropy production in open systems: the predominant role of intra-environment correlations",
"polettini_gauge":"Nonequilibrium thermodynamics as a gauge theory",
"czech_modberry":"Modular Berry connection for entangled subregions in AdS/CFT",
"kato_tee_irreducible":"Information-theoretical analysis of topological entanglement entropy and multipartite correlations",
"kato_brandao":"Quantum approximate Markov chains are thermal",
"ren_berry_heat":"Berry-phase-induced heat pumping and its impact on the fluctuation theorem",
"sinitsyn_nemenman":"Berry phase and pump effect in stochastic chemical kinetics",
"bdv_impurities":"Non-equilibrium conformal field theories with impurities",
"klich_levitov":"Quantum noise as an entanglement meter",
"dong_fradkin":"Topological entanglement entropy in Chern-Simons theories and quantum Hall fluids",
"freed_remarks":"Remarks on Chern-Simons theory",
"peltre":"Message-passing algorithms and homology",
"dhar_saito_hanggi":"Nonequilibrium density-matrix description of steady-state quantum transport",
"kapustin_saulina":"Surface operators in 3d topological field theory and 2d rational conformal field theory",
"baez_renyi":"Renyi entropy and free energy",
"gass_levin":"Many-body systems with spurious modular commutators",
"racz_zia":"Two-temperature kinetic Ising model in one dimension",
"brandner_saito":"Thermodynamic geometry of microscopic heat engines"}
for n,t in ts.items():
    for attempt in range(2):
        try:
            q=urllib.parse.quote('ti:"%s"'%t)
            d=urllib.request.urlopen(urllib.request.Request("http://export.arxiv.org/api/query?search_query=%s&max_results=2"%q,headers={'User-Agent':'Mozilla/5.0'}),timeout=40).read().decode()
            es=re.findall(r'<id>http://arxiv.org/abs/([^<]+)</id>.*?<title>(.*?)</title>.*?<name>(.*?)</name>',d,re.S)
            print(n,'=>',[(i,' '.join(x.split())[:60],a) for i,x,a in es],flush=True)
            if es: break
        except Exception as e: print(n,'ERR',str(e)[:60],flush=True)
        time.sleep(3)
    time.sleep(3)
print("DONE",flush=True)
